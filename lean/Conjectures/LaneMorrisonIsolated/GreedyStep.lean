import Conjectures.LaneMorrisonIsolated.Process
import Conjectures.LaneMorrisonIsolated.Conflict
import Mathlib.Algebra.BigOperators.Field

/-!
# One step of the weighted random greedy choice

The state consists of the selected set `R` and weights `w` on the vertices.  A vertex `v` is
selected with probability proportional to its weight.  This file estimates the change of five
statistics in one step.
-/

namespace LaneMorrisonIsolated

open Finset Real

namespace Conflict

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Conflict V)

local notation "𝐧" => (Fintype.card V : ℝ)

/-- A vertex is bad when too many choices kill both weighted entries of a triple in `T3 R x`. -/
def Bad (β : ℝ) (s : ℕ) (R : Finset V) (x : V) : Prop := β * 𝐧 * s ^ 3 < F.O R x

/-- The probability of choosing `v`. -/
noncomputable def prob (w : V → ℝ) (v : V) : ℝ := w v / ∑ x, w x

/-- The bound for the probability that a vertex is killed in one step. -/
noncomputable def haz (V : Type*) [Fintype V] (s : ℕ) : ℝ := 200 * s ^ 2 / Fintype.card V

/-- The assumptions on the state before a step. -/
structure Ctx (s : ℕ) (κ β θ : ℝ) (R : Finset V) (w : V → ℝ) : Prop where
  s_pos : 1 ≤ s
  κ_one : 1 ≤ κ
  κ_le : κ ≤ 10 * (s : ℝ) ^ 2
  large : 1200 * (s : ℝ) ^ 2 ≤ 𝐧
  β_pos : 0 < β
  θ_pos : 0 < θ
  card_lt : #R < s
  w_nonneg : ∀ x, 0 ≤ w x
  w_le : ∀ x, (1 + 2 * haz V s) * w x ≤ κ
  alive : ∀ x, w x ≠ 0 → ¬ F.Bad β s R x
  total : 𝐧 / 2 ≤ ∑ x, w x
  b4 : ∀ x, multi w (F.T4 x) coord3 ≤ 5 * 𝐧 ^ 2
  b3 : ∀ x, ¬ F.Bad β s R x → multi w (F.T3 R x) coord2 ≤ 22 * 𝐧 * s
  b2 : ∀ x, ¬ F.Bad β s R x → ∑ y ∈ F.N R x, w y ≤ 90 * s ^ 2
  b5 : ∀ x, (F.P R x : ℝ) ≤ 2 * θ * s ^ 6

omit [DecidableEq V] in
lemma haz_nonneg (s : ℕ) : 0 ≤ haz V s := by unfold haz; positivity

omit [Fintype V] [DecidableEq V] in
lemma sum_eq_multi (w' : V → ℝ) (A : Finset V) :
    ∑ x ∈ A, w' x = multi w' A (fun x (_ : Fin 1) => x) := by
  simp [multi]

namespace Ctx

variable {F} {s : ℕ} {κ β θ : ℝ} {R : Finset V} {w : V → ℝ} (h : F.Ctx s κ β θ R w)

include h

lemma s1 : (1 : ℝ) ≤ s := by exact_mod_cast h.s_pos

lemma n_pos : 0 < 𝐧 := by nlinarith [h.large, h.s1]

lemma haz_le : 6 * haz V s ≤ 1 := by
  have := h.n_pos
  unfold haz
  rw [mul_div_assoc', div_le_one this]
  linarith [h.large]

lemma haz_mul : haz V s * 𝐧 = 200 * s ^ 2 := by
  have := h.n_pos
  unfold haz
  field_simp

lemma w_le' (x : V) : w x ≤ κ := by
  have := haz_nonneg (V := V) s
  nlinarith [h.w_le x, h.w_nonneg x]

lemma total_pos : 0 < ∑ x, w x := lt_of_lt_of_le (by linarith [h.n_pos]) h.total

lemma prob_nonneg (v : V) : 0 ≤ prob w v := div_nonneg (h.w_nonneg v) h.total_pos.le

lemma prob_sum : ∑ v, prob w v = 1 := by
  unfold prob
  rw [← sum_div, div_self h.total_pos.ne']

lemma prob_le (v : V) : prob w v ≤ 2 * κ / 𝐧 := by
  unfold prob
  have hn := h.n_pos
  rw [div_le_div_iff₀ h.total_pos hn]
  nlinarith [h.w_le' v, h.total, h.w_nonneg v, h.κ_one]

/-- Averages with respect to `prob` in terms of the weights. -/
lemma sum_prob_mul_le {f : V → ℝ} (hf : 0 ≤ ∑ v, w v * f v) :
    ∑ v, prob w v * f v ≤ 2 / 𝐧 * ∑ v, w v * f v := by
  have h1 : ∑ v, prob w v * f v = (∑ v, w v * f v) / ∑ x, w x := by
    rw [sum_div]
    exact sum_congr rfl fun v _ => by unfold prob; ring
  have hn := h.n_pos
  rw [h1, div_le_iff₀ h.total_pos]
  have h2 : 1 ≤ 2 / 𝐧 * ∑ x, w x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]
    linarith [h.total]
  nlinarith

lemma hazard_le (x : V) (hx : w x ≠ 0) : hazard (F.K R) (prob w) x ≤ haz V s := by
  have hn := h.n_pos
  have h1 : hazard (F.K R) (prob w) x = ∑ v, prob w v * if v ∈ F.K R x then 1 else 0 := by
    unfold hazard
    refine sum_congr rfl fun v _ => ?_
    simp only [mem_K_comm (F := F) (R := R) (x := v) (y := x)]
    split_ifs <;> simp
  have h2 : ∑ v, w v * (if v ∈ F.K R x then (1 : ℝ) else 0) ≤ κ + 90 * s ^ 2 := by
    have h3 : ∑ v, w v * (if v ∈ F.K R x then (1 : ℝ) else 0) = ∑ v ∈ F.K R x, w v := by
      simp
    rw [h3]
    have h4 : ∑ v ∈ F.K R x, w v ≤ w x + ∑ v ∈ F.N R x, w v := by
      have h5 : F.K R x ⊆ {x} ∪ F.N R x := fun y hy => by
        rcases mem_K.1 hy with rfl | hy
        · exact mem_union_left _ (mem_singleton_self _)
        · exact mem_union_right _ hy
      refine (sum_le_sum_of_subset_of_nonneg h5 fun y _ _ => h.w_nonneg y).trans ?_
      have h6 := sum_union_inter (s₁ := {x}) (s₂ := F.N R x) (f := w)
      have h7 : 0 ≤ ∑ v ∈ {x} ∩ F.N R x, w v := sum_nonneg fun y _ => h.w_nonneg y
      rw [sum_singleton] at h6
      linarith
    linarith [h.w_le' x, h.b2 x (h.alive x hx)]
  rw [h1]
  refine (h.sum_prob_mul_le (sum_nonneg fun v _ => mul_nonneg (h.w_nonneg v)
    (by split_ifs <;> simp))).trans ?_
  unfold haz
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hn.le
  linarith [h.κ_le]

lemma hazJ (q : ℕ) (hq : q ≤ 3) : (Fintype.card (Fin q) : ℝ) * haz V s ≤ 1 / 2 := by
  rw [Fintype.card_fin]
  have : (q : ℝ) ≤ 3 := by exact_mod_cast hq
  nlinarith [haz_nonneg (V := V) s, h.haz_le]

lemma re_nonneg (v x : V) : 0 ≤ reweight (F.K R) (prob w) w v x :=
  reweight_nonneg h.w_nonneg h.hazard_le (by linarith [h.haz_le, haz_nonneg (V := V) s]) v x

lemma re_le (v x : V) : reweight (F.K R) (prob w) w v x ≤ (1 + 2 * haz V s) * w x :=
  reweight_le h.prob_nonneg h.w_nonneg h.hazard_le (by linarith [h.haz_le, haz_nonneg (V := V) s]) v x

lemma re_le_κ (v x : V) : reweight (F.K R) (prob w) w v x ≤ κ := (h.re_le v x).trans (h.w_le x)

lemma card_K (v : V) : (#(F.K R v) : ℝ) ≤ 4 * s ^ 2 := by
  exact_mod_cast card_K_le (F := F) (x := v) h.s_pos h.card_lt.le

/-! ### Changes of sums of weights over a set -/

lemma set_upper (A : Finset V) (v : V) : ∑ x ∈ A, reweight (F.K R) (prob w) w v x ≤
    (1 + 2 * haz V s) * ∑ x ∈ A, w x := by
  rw [mul_sum]
  exact sum_le_sum fun x _ => h.re_le v x

lemma set_lower (A : Finset V) (v : V) : ∑ x ∈ A, w x - κ * #(A ∩ F.K R v) ≤
    ∑ x ∈ A, reweight (F.K R) (prob w) w v x := by
  have := le_multi_reweight (s := A) (e := fun x (_ : Fin 1) => x) (κ := κ)
    h.prob_nonneg h.w_nonneg h.hazard_le h.w_le' (h.hazJ 1 (by norm_num))
    (by linarith [h.κ_one]) v (l := #(A ∩ F.K R v)) (fun _ => by rw [filter_mem_eq_inter])
  rw [← sum_eq_multi, ← sum_eq_multi] at this
  simpa using this

lemma set_mean (A : Finset V) :
    ∑ v, prob w v * ∑ x ∈ A, reweight (F.K R) (prob w) w v x = ∑ x ∈ A, w x := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_mul_reweight h.prob_sum h.hazard_le
    (by linarith [h.haz_le, haz_nonneg (V := V) s]) x

lemma κ0 : 0 < κ := by linarith [h.κ_one]

lemma sum_le_κ : ∑ x, w x ≤ κ * 𝐧 := by
  refine (sum_le_sum fun x _ => h.w_le' x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The total weight changes by at most `400 κ s ^ 2`. -/
lemma abs_total (v : V) :
    |∑ x, reweight (F.K R) (prob w) w v x - ∑ x, w x| ≤ 400 * κ * s ^ 2 := by
  have h1 := h.set_upper univ v
  have h2 := h.set_lower univ v
  rw [univ_inter] at h2
  have h3 := h.card_K v
  have h4 := h.sum_le_κ
  have h5 := h.haz_mul
  have h6 := haz_nonneg (V := V) s
  have h7 := mul_le_mul_of_nonneg_left h3 h.κ0.le
  have h8 := mul_le_mul_of_nonneg_left h4 h6
  have h9 : 0 ≤ κ * (s : ℝ) ^ 2 := mul_nonneg h.κ0.le (sq_nonneg _)
  have h10 : haz V s * (κ * 𝐧) = 200 * (κ * s ^ 2) := by linear_combination κ * h5
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The number of conflicting triples -/

lemma abs_four (x v : V) :
    |multi (reweight (F.K R) (prob w) w v) (F.T4 x) coord3 - multi w (F.T4 x) coord3| ≤
      6036 * κ ^ 3 * s ^ 2 * 𝐧 := by
  have h1 := multi_reweight_le h.prob_nonneg h.w_nonneg h.hazard_le (F.T4 x) coord3
    (h.hazJ 3 le_rfl) (haz_nonneg s) v
  have h2 := le_multi_reweight (s := F.T4 x) (e := coord3) (κ := κ)
    h.prob_nonneg h.w_nonneg h.hazard_le h.w_le' (h.hazJ 3 le_rfl) h.κ0.le v
    (l := 12 * s ^ 2 * 𝐧) (fun j => by
      have a1 : (#{t ∈ F.T4 x | coord3 t j ∈ F.K R v} : ℝ) ≤ 3 * #(F.K R v) * 𝐧 := by
        exact_mod_cast card_T4_coord (F := F) (x := x) (F.K R v) j
      have a2 := mul_le_mul_of_nonneg_right (h.card_K v) h.n_pos.le
      linarith)
  rw [Fintype.card_fin] at h1 h2
  push_cast at h1 h2
  have h3 := h.b4 x
  have h4 : haz V s * multi w (F.T4 x) coord3 ≤ haz V s * (5 * 𝐧 ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (haz_nonneg s)
  have h5 : haz V s * (5 * 𝐧 ^ 2) = 1000 * (s ^ 2 * 𝐧) := by linear_combination 5 * 𝐧 * h.haz_mul
  have h6 : 0 ≤ (s : ℝ) ^ 2 * 𝐧 := mul_nonneg (sq_nonneg _) h.n_pos.le
  have h7 : 1 * ((s : ℝ) ^ 2 * 𝐧) ≤ κ ^ 3 * (s ^ 2 * 𝐧) :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ h.κ_one) h6
  rw [abs_le]
  constructor <;> nlinarith

lemma mean_four (x : V) :
    ∑ v, prob w v * multi (reweight (F.K R) (prob w) w v) (F.T4 x) coord3 ≤
      multi w (F.T4 x) coord3 + 864 * κ ^ 3 * s ^ 4 := by
  have := sum_mul_multi_reweight (s := F.T4 x) (e := coord3) (κ := κ) h.prob_nonneg h.prob_sum
    h.w_nonneg h.hazard_le h.w_le' (h.hazJ 3 le_rfl) h.κ0.le (o := 48 * s ^ 4)
    (fun j j' hj => by
      have a1 : ∀ v, prob w v * (#{t ∈ F.T4 x | coord3 t j ∈ F.K R v ∧ coord3 t j' ∈ F.K R v} : ℝ)
          ≤ prob w v * (48 * s ^ 4) := by
        intro v
        refine mul_le_mul_of_nonneg_left ?_ (h.prob_nonneg v)
        have a2 : (#{t ∈ F.T4 x | coord3 t j ∈ F.K R v ∧ coord3 t j' ∈ F.K R v} : ℝ) ≤
            3 * #(F.K R v) * #(F.K R v) := by
          exact_mod_cast card_T4_coord_coord (F := F) (x := x) (F.K R v) hj
        have a3 := h.card_K v
        have a4 : (#(F.K R v) : ℝ) * #(F.K R v) ≤ 4 * s ^ 2 * (4 * s ^ 2) :=
          mul_le_mul a3 a3 (Nat.cast_nonneg _) (by positivity)
        linarith
      refine (sum_le_sum fun v _ => a1 v).trans (le_of_eq ?_)
      rw [← sum_mul, h.prob_sum, one_mul]) (by positivity)
  rw [Fintype.card_fin] at this
  push_cast at this
  linarith

/-! ### The number of conflicting pairs -/

/-- The bound for the new sum of conflicting pairs after the choice of `v`. -/
noncomputable def up3 (F : Conflict V) (R : Finset V) (w : V → ℝ) (x v : V) : ℝ :=
  multi (reweight (F.K R) (prob w) w v) (F.T3 R x) coord2 +
    ∑ t ∈ F.T2 v x, reweight (F.K R) (prob w) w v t.1 * reweight (F.K R) (prob w) w v t.2

lemma le_up3 {w' : V → ℝ} (x v : V) (h0 : ∀ y, 0 ≤ w' y)
    (h1 : ∀ y, w' y ≤ reweight (F.K R) (prob w) w v y) :
    multi w' (F.T3 (insert v R) x) coord2 ≤ up3 F R w x v := by
  have h2 : ∀ t : V × V × V, 0 ≤ ∏ j, w' (coord2 t j) := fun t => prod_nonneg fun j _ => h0 _
  refine (sum_le_sum_of_subset_of_nonneg T3_insert_subset fun t _ _ => h2 t).trans ?_
  have h3 := sum_union_inter (s₁ := F.T3 R x) (s₂ := (F.T2 v x).image fun t => (t.1, t.2, v))
    (f := fun t => ∏ j, w' (coord2 t j))
  have h4 : 0 ≤ ∑ t ∈ F.T3 R x ∩ (F.T2 v x).image fun t => (t.1, t.2, v), ∏ j, w' (coord2 t j) :=
    sum_nonneg fun t _ => h2 t
  have h5 : multi w' (F.T3 R x) coord2 ≤ multi (reweight (F.K R) (prob w) w v) (F.T3 R x) coord2 :=
    multi_mono h0 _ _ h1
  have h6 : ∑ t ∈ (F.T2 v x).image fun t => (t.1, t.2, v), ∏ j, w' (coord2 t j) =
      ∑ t ∈ F.T2 v x, w' t.1 * w' t.2 := by
    rw [sum_image]
    · exact sum_congr rfl fun t _ => by simp [coord2]
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - hab
      simpa using hab
  have h7 : ∑ t ∈ F.T2 v x, w' t.1 * w' t.2 ≤ ∑ t ∈ F.T2 v x,
      reweight (F.K R) (prob w) w v t.1 * reweight (F.K R) (prob w) w v t.2 :=
    sum_le_sum fun t _ => mul_le_mul (h1 _) (h1 _) (h0 _) (h.re_nonneg _ _)
  unfold multi at h5
  unfold up3 multi
  linarith

lemma T2_le (x v : V) : ∑ t ∈ F.T2 v x,
    reweight (F.K R) (prob w) w v t.1 * reweight (F.K R) (prob w) w v t.2 ≤ κ ^ 2 * (3 * 𝐧) := by
  have h1 : ∀ t ∈ F.T2 v x,
      reweight (F.K R) (prob w) w v t.1 * reweight (F.K R) (prob w) w v t.2 ≤ κ ^ 2 := fun t _ => by
    rw [sq]
    exact mul_le_mul (h.re_le_κ _ _) (h.re_le_κ _ _) (h.re_nonneg _ _) h.κ0.le
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact_mod_cast card_T2_le (F := F) (x := x) (v := v)

lemma T2_nonneg (x v : V) : 0 ≤ ∑ t ∈ F.T2 v x,
    reweight (F.K R) (prob w) w v t.1 * reweight (F.K R) (prob w) w v t.2 :=
  sum_nonneg fun _ _ => mul_nonneg (h.re_nonneg _ _) (h.re_nonneg _ _)

lemma T2_mean (x : V) : ∑ v, prob w v * ∑ t ∈ F.T2 v x,
    reweight (F.K R) (prob w) w v t.1 * reweight (F.K R) (prob w) w v t.2 ≤ 20 * 𝐧 := by
  have h1 : ∀ v, ∑ t ∈ F.T2 v x,
      reweight (F.K R) (prob w) w v t.1 * reweight (F.K R) (prob w) w v t.2 ≤
      2 * ∑ t ∈ F.T2 v x, w t.1 * w t.2 := by
    intro v
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    have a0 := haz_nonneg (V := V) s
    have a1 := h.haz_le
    have a2 := mul_le_mul (h.re_le v t.1) (h.re_le v t.2) (h.re_nonneg _ _)
      (mul_nonneg (by linarith) (h.w_nonneg _))
    have a3 := mul_nonneg (h.w_nonneg t.1) (h.w_nonneg t.2)
    have a4 : (1 + 2 * haz V s) * (1 + 2 * haz V s) ≤ 2 := by nlinarith
    calc _ ≤ _ := a2
      _ = (1 + 2 * haz V s) * (1 + 2 * haz V s) * (w t.1 * w t.2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a4 a3
  have h2 : ∑ v, w v * ∑ t ∈ F.T2 v x, w t.1 * w t.2 = multi w (F.T4 x) coord3 := by
    unfold multi T2 T4
    simp only [mul_sum, sum_filter]
    rw [sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    simp only [coord3, Fin.prod_univ_three]
    split_ifs
    · change w c * (w a * w b) = w a * w b * w c
      ring
    · simp
  have h3 : ∀ v, 0 ≤ w v * ∑ t ∈ F.T2 v x, w t.1 * w t.2 := fun v =>
    mul_nonneg (h.w_nonneg v) (sum_nonneg fun t _ => mul_nonneg (h.w_nonneg _) (h.w_nonneg _))
  have h4 := h.sum_prob_mul_le (sum_nonneg fun v _ => h3 v)
  have hn := h.n_pos
  rw [h2] at h4
  have h5 : 2 / 𝐧 * multi w (F.T4 x) coord3 ≤ 2 / 𝐧 * (5 * 𝐧 ^ 2) :=
    mul_le_mul_of_nonneg_left (h.b4 x) (by positivity)
  have h6 : 2 / 𝐧 * (5 * 𝐧 ^ 2) = 10 * 𝐧 := by field_simp; norm_num
  calc _ ≤ ∑ v, prob w v * (2 * ∑ t ∈ F.T2 v x, w t.1 * w t.2) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (h.prob_nonneg v)
    _ = 2 * ∑ v, prob w v * ∑ t ∈ F.T2 v x, w t.1 * w t.2 := by
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by ring
    _ ≤ _ := by linarith

lemma up3_mean {x : V} (hx : ¬ F.Bad β s R x) : ∑ v, prob w v * up3 F R w x v ≤
    multi w (F.T3 R x) coord2 + 20 * 𝐧 + 16 * κ ^ 3 * β * s ^ 3 := by
  have hn := h.n_pos
  have hO : ∑ v, prob w v * (#{t ∈ F.T3 R x | t.1 ∈ F.K R v ∧ t.2.1 ∈ F.K R v} : ℝ) ≤
      2 * κ * β * s ^ 3 := by
    have h1 : (F.O R x : ℝ) ≤ β * 𝐧 * s ^ 3 := not_lt.1 hx
    calc _ ≤ ∑ v, 2 * κ / 𝐧 * (#{t ∈ F.T3 R x | t.1 ∈ F.K R v ∧ t.2.1 ∈ F.K R v} : ℝ) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h.prob_le v) (Nat.cast_nonneg _)
      _ = 2 * κ / 𝐧 * F.O R x := by unfold O; push_cast; rw [mul_sum]
      _ ≤ 2 * κ / 𝐧 * (β * 𝐧 * s ^ 3) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith [h.κ0]) hn.le)
      _ = _ := by field_simp
  have h1 := sum_mul_multi_reweight (s := F.T3 R x) (e := coord2) (κ := κ) h.prob_nonneg h.prob_sum
    h.w_nonneg h.hazard_le h.w_le' (h.hazJ 2 (by norm_num)) h.κ0.le (o := 2 * κ * β * s ^ 3)
    (fun j j' hj => by
      refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) hO
      congr 3
      refine filter_congr fun t _ => ?_
      fin_cases j <;> fin_cases j' <;> simp_all [coord2, and_comm])
    (by have := h.κ0; have := h.β_pos; positivity)
  rw [Fintype.card_fin] at h1
  push_cast at h1
  have h2 := h.T2_mean x
  have h3 : ∑ v, prob w v * up3 F R w x v =
      ∑ v, prob w v * multi (reweight (F.K R) (prob w) w v) (F.T3 R x) coord2 +
      ∑ v, prob w v * ∑ t ∈ F.T2 v x,
        reweight (F.K R) (prob w) w v t.1 * reweight (F.K R) (prob w) w v t.2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by unfold up3; ring
  rw [h3]
  nlinarith

lemma up3_abs {x : V} (hx : ¬ F.Bad β s R x) (v : V) :
    |up3 F R w x v - multi w (F.T3 R x) coord2| ≤ κ ^ 2 * (17624 * s ^ 3 + 3 * 𝐧) := by
  have h1 := multi_reweight_le h.prob_nonneg h.w_nonneg h.hazard_le (F.T3 R x) coord2
    (h.hazJ 2 (by norm_num)) (haz_nonneg s) v
  have h2 := le_multi_reweight (s := F.T3 R x) (e := coord2) (κ := κ)
    h.prob_nonneg h.w_nonneg h.hazard_le h.w_le' (h.hazJ 2 (by norm_num)) h.κ0.le v
    (l := 12 * s ^ 3) (fun j => by
      have a1 : (#{t ∈ F.T3 R x | coord2 t j ∈ F.K R v} : ℝ) ≤ 3 * #(F.K R v) * #R := by
        exact_mod_cast card_T3_coord (F := F) (x := x) (F.K R v) j
      have a2 : (#R : ℝ) ≤ s := by exact_mod_cast h.card_lt.le
      have a3 : (#(F.K R v) : ℝ) * #R ≤ 4 * s ^ 2 * s :=
        mul_le_mul (h.card_K v) a2 (Nat.cast_nonneg _) (by positivity)
      linarith)
  rw [Fintype.card_fin] at h1 h2
  push_cast at h1 h2
  have h3 := h.b3 x hx
  have h4 : haz V s * multi w (F.T3 R x) coord2 ≤ haz V s * (22 * 𝐧 * s) :=
    mul_le_mul_of_nonneg_left h3 (haz_nonneg s)
  have h5 : haz V s * (22 * 𝐧 * s) = 4400 * s ^ 3 := by linear_combination 22 * s * h.haz_mul
  have h6 : 0 ≤ (s : ℝ) ^ 3 := by positivity
  have h7 : 1 * (s : ℝ) ^ 3 ≤ κ ^ 2 * s ^ 3 :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ h.κ_one) h6
  have h8 := h.T2_le x v
  have h9 := h.T2_nonneg x v
  have h10 : 0 ≤ κ ^ 2 * 𝐧 := mul_nonneg (sq_nonneg _) h.n_pos.le
  unfold up3
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The weight of the conflict partners -/

/-- The bound for the new weight of the conflict partners of `x` after the choice of `v`. -/
noncomputable def up2 (F : Conflict V) (R : Finset V) (w : V → ℝ) (x v : V) : ℝ :=
  ∑ y ∈ F.N R x, reweight (F.K R) (prob w) w v y + ∑ y ∈ F.D R v x, reweight (F.K R) (prob w) w v y

omit h in
lemma le_up2 {w' : V → ℝ} (x v : V) (h0 : ∀ y, 0 ≤ w' y)
    (h1 : ∀ y, w' y ≤ reweight (F.K R) (prob w) w v y) :
    ∑ y ∈ F.N (insert v R) x, w' y ≤ up2 F R w x v := by
  refine (sum_le_sum_of_subset_of_nonneg N_insert_subset fun t _ _ => h0 t).trans ?_
  have h3 := sum_union_inter (s₁ := F.N R x) (s₂ := F.D R v x) (f := w')
  have h4 : 0 ≤ ∑ t ∈ F.N R x ∩ F.D R v x, w' t := sum_nonneg fun t _ => h0 t
  have h5 := sum_le_sum fun y (_ : y ∈ F.N R x) => h1 y
  have h6 := sum_le_sum fun y (_ : y ∈ F.D R v x) => h1 y
  unfold up2
  linarith

lemma D_nonneg (x v : V) : 0 ≤ ∑ y ∈ F.D R v x, reweight (F.K R) (prob w) w v y :=
  sum_nonneg fun _ _ => h.re_nonneg _ _

lemma D_le (x v : V) : ∑ y ∈ F.D R v x, reweight (F.K R) (prob w) w v y ≤ 3 * κ * s := by
  refine (sum_le_sum fun y _ => h.re_le_κ v y).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have : (#(F.D R v x) : ℝ) ≤ 3 * s := by exact_mod_cast card_D_le' (F := F) h.card_lt.le
  nlinarith [h.κ0]

lemma up2_mean {x : V} (hx : ¬ F.Bad β s R x) : ∑ v, prob w v * up2 F R w x v ≤
    ∑ y ∈ F.N R x, w y + 88 * s := by
  have h1 : ∀ v, ∑ y ∈ F.D R v x, reweight (F.K R) (prob w) w v y ≤ 2 * ∑ y ∈ F.D R v x, w y := by
    intro v
    refine (h.set_upper _ v).trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun y _ => h.w_nonneg y))
    linarith [h.haz_le, haz_nonneg (V := V) s]
  have h2 : ∑ v, w v * ∑ y ∈ F.D R v x, w y ≤ multi w (F.T3 R x) coord2 := by
    have a1 : ∑ v, w v * ∑ y ∈ F.D R v x, w y =
        ∑ q ∈ (univ : Finset (V × V)) with q.2 ∈ F.D R q.1 x, w q.1 * w q.2 := by
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum, ← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    have a2 : ((univ : Finset (V × V)).filter fun q => q.2 ∈ F.D R q.1 x) ⊆
        (F.T3 R x).image fun t => (t.1, t.2.1) := by
      rintro ⟨v, y⟩ hq
      obtain ⟨a, ha, hQ⟩ := mem_D.1 (mem_filter.1 hq).2
      exact mem_image.2 ⟨(v, y, a), mem_T3.2 ⟨ha,
        F.swap34 (F.swap12 (F.swap23 (F.swap12 hQ)))⟩, rfl⟩
    rw [a1]
    refine (sum_le_sum_of_subset_of_nonneg a2 fun q _ _ =>
      mul_nonneg (h.w_nonneg _) (h.w_nonneg _)).trans ?_
    refine (sum_image_le_of_nonneg fun t _ => mul_nonneg (h.w_nonneg _) (h.w_nonneg _)).trans
      (le_of_eq ?_)
    unfold multi
    exact sum_congr rfl fun t _ => by simp [coord2]
  have h3 : ∀ v, 0 ≤ w v * ∑ y ∈ F.D R v x, w y := fun v =>
    mul_nonneg (h.w_nonneg v) (sum_nonneg fun t _ => h.w_nonneg _)
  have h4 := h.sum_prob_mul_le (sum_nonneg fun v _ => h3 v)
  have hn := h.n_pos
  have h5 : 2 / 𝐧 * ∑ v, w v * ∑ y ∈ F.D R v x, w y ≤ 2 / 𝐧 * (22 * 𝐧 * s) :=
    mul_le_mul_of_nonneg_left (h2.trans (h.b3 x hx)) (by positivity)
  have h6 : 2 / 𝐧 * (22 * 𝐧 * s) = 44 * s := by field_simp; ring
  have h7 : ∑ v, prob w v * ∑ y ∈ F.D R v x, reweight (F.K R) (prob w) w v y ≤ 88 * s := by
    calc _ ≤ ∑ v, prob w v * (2 * ∑ y ∈ F.D R v x, w y) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (h.prob_nonneg v)
      _ = 2 * ∑ v, prob w v * ∑ y ∈ F.D R v x, w y := by
          rw [mul_sum]
          exact sum_congr rfl fun v _ => by ring
      _ ≤ _ := by linarith
  have h8 := h.set_mean (F.N R x)
  have h9 : ∑ v, prob w v * up2 F R w x v =
      ∑ v, prob w v * ∑ y ∈ F.N R x, reweight (F.K R) (prob w) w v y +
      ∑ v, prob w v * ∑ y ∈ F.D R v x, reweight (F.K R) (prob w) w v y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by unfold up2; ring
  linarith

lemma N_upper {x : V} (hx : ¬ F.Bad β s R x) (v : V) :
    ∑ y ∈ F.N R x, reweight (F.K R) (prob w) w v y - ∑ y ∈ F.N R x, w y ≤
      180 * haz V s * s ^ 2 := by
  have h1 := h.set_upper (F.N R x) v
  have h2 := mul_le_mul_of_nonneg_left (h.b2 x hx) (haz_nonneg (V := V) s)
  linarith

lemma up2_upper {x : V} (hx : ¬ F.Bad β s R x) (v : V) :
    up2 F R w x v - ∑ y ∈ F.N R x, w y ≤ 180 * haz V s * s ^ 2 + 3 * κ * s := by
  have h1 := h.N_upper hx v
  have h2 := h.D_le x v
  unfold up2
  linarith

lemma up2_sq {x : V} (hx : ¬ F.Bad β s R x) :
    ∑ v, prob w v * (up2 F R w x v - ∑ y ∈ F.N R x, w y) ^ 2 ≤
      3 * ((180 * haz V s * s ^ 2) ^ 2 + (3 * κ * s) ^ 2 + 2 * κ ^ 2 +
        8 * κ ^ 3 * θ * s ^ 6 / 𝐧) := by
  have hn := h.n_pos
  have h1 : ∀ v, (up2 F R w x v - ∑ y ∈ F.N R x, w y) ^ 2 ≤
      3 * ((180 * haz V s * s ^ 2) ^ 2 + (3 * κ * s) ^ 2 + 2 * κ ^ 2) +
        6 * κ ^ 2 * (F.cod R x v : ℝ) ^ 2 := by
    intro v
    have a1 := h.N_upper hx v
    have a2 := h.set_lower (F.N R x) v
    have a3 := h.D_le x v
    have a4 := h.D_nonneg x v
    have a5 : (#(F.N R x ∩ F.K R v) : ℝ) ≤ 1 + F.cod R x v := by
      have : #(F.N R x ∩ F.K R v) ≤ 1 + F.cod R x v := by
        have b : F.N R x ∩ F.K R v ⊆ {v} ∪ (F.N R x ∩ F.N R v) := fun y hy => by
          obtain ⟨b1, b2⟩ := mem_inter.1 hy
          rcases mem_K.1 b2 with rfl | b2
          · exact mem_union_left _ (mem_singleton_self _)
          · exact mem_union_right _ (mem_inter.2 ⟨b1, b2⟩)
        exact (card_le_card b).trans ((card_union_le _ _).trans (by simp [cod]))
      exact_mod_cast this
    have a6 := mul_le_mul_of_nonneg_left a5 h.κ0.le
    unfold up2
    set A := ∑ y ∈ F.N R x, reweight (F.K R) (prob w) w v y - ∑ y ∈ F.N R x, w y
    set B := ∑ y ∈ F.D R v x, reweight (F.K R) (prob w) w v y
    set a := 180 * haz V s * s ^ 2
    set b := 3 * κ * s
    set c : ℝ := (F.cod R x v : ℝ)
    have hc : 0 ≤ c := Nat.cast_nonneg _
    have ha : 0 ≤ a := by have := haz_nonneg (V := V) s; positivity
    have hA2 : -(κ * (1 + c)) ≤ A := by linarith
    have hA : A ^ 2 ≤ a ^ 2 + (κ * (1 + c)) ^ 2 := by
      rcases le_total 0 A with hA0 | hA0
      · nlinarith [sq_nonneg (κ * (1 + c))]
      · nlinarith [sq_nonneg a]
    have hB : B ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ a4 a3 2
    have hc2 : (κ * (1 + c)) ^ 2 ≤ 2 * κ ^ 2 + 2 * κ ^ 2 * c ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg κ) (sq_nonneg (1 - c))]
    have hs : ∑ y ∈ F.N R x, reweight (F.K R) (prob w) w v y + B - ∑ y ∈ F.N R x, w y = A + B := by
      simp only [A]
      ring
    rw [hs]
    nlinarith [sq_nonneg (A - B), sq_nonneg κ, sq_nonneg a, sq_nonneg b,
      mul_nonneg (sq_nonneg κ) (sq_nonneg c)]
  have h2 : ∑ v, prob w v * (F.cod R x v : ℝ) ^ 2 ≤ 4 * κ * θ * s ^ 6 / 𝐧 := by
    have b1 : (F.P R x : ℝ) = ∑ v, (F.cod R x v : ℝ) ^ 2 := by unfold P; push_cast; rfl
    calc _ ≤ ∑ v, 2 * κ / 𝐧 * (F.cod R x v : ℝ) ^ 2 :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h.prob_le v) (sq_nonneg _)
      _ = 2 * κ / 𝐧 * F.P R x := by rw [b1, mul_sum]
      _ ≤ 2 * κ / 𝐧 * (2 * θ * s ^ 6) :=
          mul_le_mul_of_nonneg_left (h.b5 x) (div_nonneg (by linarith [h.κ0]) hn.le)
      _ = _ := by ring
  calc _ ≤ ∑ v, prob w v * (3 * ((180 * haz V s * s ^ 2) ^ 2 + (3 * κ * s) ^ 2 + 2 * κ ^ 2) +
        6 * κ ^ 2 * (F.cod R x v : ℝ) ^ 2) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (h.prob_nonneg v)
    _ = 3 * ((180 * haz V s * s ^ 2) ^ 2 + (3 * κ * s) ^ 2 + 2 * κ ^ 2) +
        6 * κ ^ 2 * ∑ v, prob w v * (F.cod R x v : ℝ) ^ 2 := by
        simp only [mul_add, sum_add_distrib]
        rw [← sum_mul, ← sum_mul, ← sum_mul, h.prob_sum, mul_sum]
        congr 1
        · ring
        · exact sum_congr rfl fun v _ => by ring
    _ ≤ 3 * ((180 * haz V s * s ^ 2) ^ 2 + (3 * κ * s) ^ 2 + 2 * κ ^ 2) +
        6 * κ ^ 2 * (4 * κ * θ * s ^ 6 / 𝐧) := by gcongr
    _ = _ := by ring

end Ctx

end Conflict

end LaneMorrisonIsolated
