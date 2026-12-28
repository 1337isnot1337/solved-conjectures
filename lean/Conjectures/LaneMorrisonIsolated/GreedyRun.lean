import Conjectures.LaneMorrisonIsolated.GreedyStep
import Mathlib.Data.Fintype.Option

/-!
# A run of the weighted random greedy choice

If the numerical conditions `Params` hold, then the greedy choice produces a conflict-free set of
the prescribed order.
-/

namespace LaneMorrisonIsolated

open Finset Real

/-- The numerical conditions for a run of length `s` on `n` vertices. -/
structure Params (n s κ β θ lam : ℝ) : Prop where
  κ_one : 1 ≤ κ
  κ_le : κ ≤ 10 * s ^ 2
  large : 1200 * s ^ 2 ≤ n
  β_pos : 0 < β
  θ_pos : 0 < θ
  bad : 120 * κ * s ^ 2 ≤ β * n
  vW : lam ^ 2 * (4000 * κ * s ^ 2 / n) ^ 2 * s ≤ 1
  v4 : lam ^ 2 * (6036 * κ ^ 3 * s ^ 2 / n) ^ 2 * s ≤ 1
  d4 : s * (864 * κ ^ 3 * s ^ 4 / n ^ 2) ≤ 1
  v3 : lam ^ 2 * (κ ^ 2 * (17624 * s ^ 3 + 3 * n) / (n * s)) ^ 2 * s ≤ 1
  d3 : s * ((20 * n + 16 * κ ^ 3 * β * s ^ 3) / (n * s)) ≤ 21
  v2 : lam ^ 2 * (3 * ((180 * (200 * s ^ 2 / n) * s ^ 2) ^ 2 + (3 * κ * s) ^ 2 + 2 * κ ^ 2 +
    8 * κ ^ 3 * θ * s ^ 6 / n) / s ^ 4) * s ≤ 1
  d5 : s * ((324 * (2 * κ / n) * s ^ 7 + 297 * s ^ 4) / (θ * s ^ 6)) ≤ 1
  u5 : lam * (162 * s ^ 5 / (θ * s ^ 6)) ≤ 1
  v5 : lam ^ 2 * (162 * s ^ 5 / (θ * s ^ 6) *
    ((324 * (2 * κ / n) * s ^ 7 + 297 * s ^ 4) / (θ * s ^ 6))) * s ≤ 1

/-- Moments of a statistic with a uniform bound. -/
lemma moments_of_abs_le {V : Type*} [Fintype V] {p u : V → ℝ} {U lam s : ℝ} (hp : ∀ v, 0 ≤ p v)
    (hp1 : ∑ v, p v = 1) (hs : 1 ≤ s) (hu : ∀ v, |u v| ≤ U)
    (hU : lam ^ 2 * U ^ 2 * s ≤ 1) :
    (∀ v, lam * u v ≤ 1) ∧ ∑ v, p v * u v ^ 2 ≤ U ^ 2 := by
  have h1 : ∀ v, u v ^ 2 ≤ U ^ 2 := fun v => sq_le_sq' (abs_le.1 (hu v)).1 (abs_le.1 (hu v)).2
  constructor
  · intro v
    have h2 : (lam * u v) ^ 2 ≤ 1 := by
      have h3 : (lam * U) ^ 2 ≤ (lam * U) ^ 2 * s := le_mul_of_one_le_right (sq_nonneg _) hs
      have h4 := mul_le_mul_of_nonneg_left (h1 v) (sq_nonneg lam)
      nlinarith
    exact (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))).2
  · calc _ ≤ ∑ v, p v * U ^ 2 := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (hp v)
      _ = _ := by rw [← sum_mul, hp1, one_mul]

namespace Conflict

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Conflict V)

local notation "𝐧" => (Fintype.card V : ℝ)

open scoped Classical in
/-- The statistics of a state. -/
noncomputable def stat (s : ℕ) (κ β θ : ℝ) : Option (Fin 4 × V) → Finset V × (V → ℝ) → ℝ
  | none, σ => -(10 * (∑ x, σ.2 x + κ * #{x | F.Bad β s σ.1 x})) / 𝐧
  | some (0, x), σ => multi σ.2 (F.T4 x) coord3 / 𝐧 ^ 2
  | some (1, x), σ => if F.Bad β s σ.1 x then 0 else multi σ.2 (F.T3 σ.1 x) coord2 / (𝐧 * s)
  | some (2, x), σ => if F.Bad β s σ.1 x then 0 else (∑ y ∈ F.N σ.1 x, σ.2 y) / s ^ 2
  | some (3, x), σ => (F.P σ.1 x : ℝ) / (θ * s ^ 6)

/-- The upper bounds for the statistics. -/
def statMax : Option (Fin 4 × V) → ℝ
  | none => -9
  | some (0, _) => 5
  | some (1, _) => 22
  | some (2, _) => 90
  | some (3, _) => 2

/-- The bounds for the mean increase of the statistics in one step. -/
noncomputable def statDrift (s : ℕ) (κ β θ : ℝ) : Option (Fin 4 × V) → ℝ
  | none => 0
  | some (0, _) => 864 * κ ^ 3 * s ^ 4 / 𝐧 ^ 2
  | some (1, _) => (20 * 𝐧 + 16 * κ ^ 3 * β * s ^ 3) / (𝐧 * s)
  | some (2, _) => 88 / s
  | some (3, _) => (324 * (2 * κ / 𝐧) * s ^ 7 + 297 * s ^ 4) / (θ * s ^ 6)

/-- The bounds for the mean square of the increase of the statistics in one step. -/
noncomputable def statVar (s : ℕ) (κ θ : ℝ) : Option (Fin 4 × V) → ℝ
  | none => (4000 * κ * s ^ 2 / 𝐧) ^ 2
  | some (0, _) => (6036 * κ ^ 3 * s ^ 2 / 𝐧) ^ 2
  | some (1, _) => (κ ^ 2 * (17624 * s ^ 3 + 3 * 𝐧) / (𝐧 * s)) ^ 2
  | some (2, _) => 3 * ((180 * (200 * s ^ 2 / 𝐧) * s ^ 2) ^ 2 + (3 * κ * s) ^ 2 + 2 * κ ^ 2 +
      8 * κ ^ 3 * θ * s ^ 6 / 𝐧) / s ^ 4
  | some (3, _) => 162 * s ^ 5 / (θ * s ^ 6) *
      ((324 * (2 * κ / 𝐧) * s ^ 7 + 297 * s ^ 4) / (θ * s ^ 6))

open scoped Classical in
/-- The state after the choice of `v`. -/
noncomputable def nextState (s : ℕ) (β : ℝ) (σ : Finset V × (V → ℝ)) (v : V) :
    Finset V × (V → ℝ) :=
  (insert v σ.1, fun x => if F.Bad β s (insert v σ.1) x then 0 else
    reweight (F.K σ.1) (prob σ.2) σ.2 v x)

/-- The properties of a state after `t` steps. -/
structure Inv (s : ℕ) (β : ℝ) (t : ℕ) (σ : Finset V × (V → ℝ)) : Prop where
  card : #σ.1 = t
  free : ∀ a ∈ σ.1, ∀ b ∈ σ.1, ∀ c ∈ σ.1, ∀ d ∈ σ.1, ¬ F.Q a b c d
  nonneg : ∀ x, 0 ≤ σ.2 x
  le : ∀ x, σ.2 x ≤ (1 + 2 * haz V s) ^ t
  notMem : ∀ x, σ.2 x ≠ 0 → x ∉ σ.1
  noConflict : ∀ x, σ.2 x ≠ 0 → ∀ a ∈ σ.1, ∀ b ∈ σ.1, ∀ c ∈ σ.1, ¬ F.Q a b c x
  alive : ∀ x, σ.2 x ≠ 0 → ¬ F.Bad β s σ.1 x

variable {F} {s : ℕ} {κ β θ lam : ℝ}

lemma Bad.mono {R R' : Finset V} {x : V} (h : F.Bad β s R x) (hR : R ⊆ R') : F.Bad β s R' x :=
  lt_of_lt_of_le h (by exact_mod_cast O_mono hR)

open scoped Classical in
lemma card_bad_le (hs : 1 ≤ s) (hn : 0 < 𝐧) {R : Finset V} (hR : #R ≤ s) :
    β * #{x | F.Bad β s R x} ≤ 48 * s ^ 2 := by
  have h1 : (∑ x, (F.O R x : ℝ)) ≤ 48 * 𝐧 * s ^ 5 := by exact_mod_cast sum_O_le (F := F) hs hR
  have h2 : #{x | F.Bad β s R x} * (β * 𝐧 * s ^ 3) ≤ ∑ x, (F.O R x : ℝ) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun x => (F.O R x : ℝ)) _ fun x hx => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _)
    exact (mem_filter.1 hx).2.le
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h3 : 0 < 𝐧 * (s : ℝ) ^ 3 := by positivity
  refine le_of_mul_le_mul_right ?_ h3
  calc _ = #{x | F.Bad β s R x} * (β * 𝐧 * s ^ 3) := by ring
    _ ≤ _ := h2.trans h1
    _ = _ := by ring

lemma Inv.ctx (hs : 1 ≤ s) (hP : Params 𝐧 s κ β θ lam) (hκ : (1 + 2 * haz V s) ^ s ≤ κ) {t : ℕ}
    (ht : t < s) {σ : Finset V × (V → ℝ)} (h : F.Inv s β t σ)
    (hF : ∀ i, F.stat s κ β θ i σ ≤ statMax i) : F.Ctx s κ β θ σ.1 σ.2 := by
  classical
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hn : 0 < 𝐧 := by nlinarith [hP.large]
  have hh := haz_nonneg (V := V) s
  refine ⟨hs, hP.κ_one, hP.κ_le, hP.large, hP.β_pos, hP.θ_pos, h.card ▸ ht, h.nonneg, fun x => ?_,
    h.alive, ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · calc _ ≤ (1 + 2 * haz V s) * (1 + 2 * haz V s) ^ t :=
          mul_le_mul_of_nonneg_left (h.le x) (by linarith)
      _ = (1 + 2 * haz V s) ^ (t + 1) := by ring
      _ ≤ (1 + 2 * haz V s) ^ s := pow_le_pow_right₀ (by linarith) ht
      _ ≤ κ := hκ
  · have h1 := hF none
    simp only [stat, statMax] at h1
    rw [div_le_iff₀ hn] at h1
    have h2 := card_bad_le (F := F) (β := β) hs hn (h.card ▸ ht.le)
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [hP.κ_one] : 0 ≤ κ)
    have h4 : κ * #{x | F.Bad β s σ.1 x} ≤ 2 / 5 * 𝐧 := by
      refine le_of_mul_le_mul_left ?_ hP.β_pos
      linarith [hP.bad]
    linarith
  · have h1 := hF (some (0, x))
    simp only [stat, statMax] at h1
    rwa [div_le_iff₀ (by positivity)] at h1
  · have h1 := hF (some (1, x))
    simp only [stat, statMax, hx, ite_false] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  · have h1 := hF (some (2, x))
    simp only [stat, statMax, hx, ite_false] at h1
    rwa [div_le_iff₀ (by positivity)] at h1
  · have h1 := hF (some (3, x))
    have := hP.θ_pos
    simp only [stat, statMax] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    linarith

lemma Inv.next {t : ℕ} {σ : Finset V × (V → ℝ)} (h : F.Inv s β t σ)
    (hC : F.Ctx s κ β θ σ.1 σ.2) {v : V} (hv : 0 < prob σ.2 v) :
    F.Inv s β (t + 1) (F.nextState s β σ v) := by
  have hv0 : σ.2 v ≠ 0 := fun h0 => by simp [prob, h0] at hv
  have hh := haz_nonneg (V := V) s
  have hne : ∀ x, (F.nextState s β σ v).2 x ≠ 0 →
      ¬ F.Bad β s (insert v σ.1) x ∧ x ∉ F.K σ.1 v ∧ σ.2 x ≠ 0 := by
    intro x hx
    simp only [nextState] at hx
    split_ifs at hx with h1
    · exact absurd rfl hx
    · unfold reweight at hx
      split_ifs at hx with h2
      · exact absurd rfl hx
      · exact ⟨h1, h2, fun h3 => hx (by simp [h3])⟩
  refine ⟨?_, free_insert h.free (h.noConflict v hv0), fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => (hne x hx).1⟩
  · simp only [nextState]
    rw [card_insert_of_notMem (h.notMem v hv0), h.card]
  · simp only [nextState]
    split_ifs
    · exact le_rfl
    · exact hC.re_nonneg v x
  · simp only [nextState]
    split_ifs
    · positivity
    · calc _ ≤ _ := hC.re_le v x
        _ ≤ (1 + 2 * haz V s) * (1 + 2 * haz V s) ^ t :=
          mul_le_mul_of_nonneg_left (h.le x) (by linarith)
        _ = _ := by ring
  · obtain ⟨-, h2, h3⟩ := hne x hx
    simp only [nextState, mem_insert, not_or]
    exact ⟨fun hxv => h2 (mem_K.2 (Or.inl hxv)), h.notMem x h3⟩
  · obtain ⟨-, h2, h3⟩ := hne x hx
    exact no_conflict_insert (h.noConflict x h3) fun hN => h2 (mem_K.2 (Or.inr hN))

open scoped Classical in
/-- The bounds for the increases of the statistics when `v` is chosen. -/
noncomputable def incr (F : Conflict V) (s : ℕ) (β θ : ℝ) (σ : Finset V × (V → ℝ)) :
    Option (Fin 4 × V) → V → ℝ
  | none, v => -(10 * (∑ x, reweight (F.K σ.1) (prob σ.2) σ.2 v x - ∑ x, σ.2 x)) / 𝐧
  | some (0, x), v => (multi (reweight (F.K σ.1) (prob σ.2) σ.2 v) (F.T4 x) coord3 -
      multi σ.2 (F.T4 x) coord3) / 𝐧 ^ 2
  | some (1, x), v => if F.Bad β s σ.1 x then 0 else
      (Ctx.up3 F σ.1 σ.2 x v - multi σ.2 (F.T3 σ.1 x) coord2) / (𝐧 * s)
  | some (2, x), v => if F.Bad β s σ.1 x then 0 else
      (Ctx.up2 F σ.1 σ.2 x v - ∑ y ∈ F.N σ.1 x, σ.2 y) / s ^ 2
  | some (3, x), v => ((F.P (insert v σ.1) x : ℝ) - F.P σ.1 x) / (θ * s ^ 6)

lemma Inv.stat_next {σ : Finset V × (V → ℝ)} (hC : F.Ctx s κ β θ σ.1 σ.2)
    (i : Option (Fin 4 × V)) (v : V) :
    F.stat s κ β θ i (F.nextState s β σ v) ≤ F.stat s κ β θ i σ + incr F s β θ σ i v := by
  classical
  have hn := hC.n_pos
  have hs' := hC.s1
  have h0 : ∀ y, 0 ≤ (F.nextState s β σ v).2 y := fun y => by
    simp only [nextState]
    split_ifs
    · exact le_rfl
    · exact hC.re_nonneg v y
  have h1 : ∀ y, (F.nextState s β σ v).2 y ≤ reweight (F.K σ.1) (prob σ.2) σ.2 v y := fun y => by
    simp only [nextState]
    split_ifs
    · exact hC.re_nonneg v y
    · exact le_rfl
  have hsub : σ.1 ⊆ (F.nextState s β σ v).1 := subset_insert _ _
  match i with
  | none =>
    simp only [stat, incr]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    have h2 : ∑ x, reweight (F.K σ.1) (prob σ.2) σ.2 v x ≤ ∑ x, (F.nextState s β σ v).2 x +
        κ * (#{x | F.Bad β s (F.nextState s β σ v).1 x} - #{x | F.Bad β s σ.1 x}) := by
      have h3 : ∀ x, reweight (F.K σ.1) (prob σ.2) σ.2 v x ≤ (F.nextState s β σ v).2 x +
          κ * ((if F.Bad β s (F.nextState s β σ v).1 x then 1 else 0) -
            if F.Bad β s σ.1 x then 1 else 0) := by
        intro x
        by_cases a : F.Bad β s σ.1 x
        · have a1 : σ.2 x = 0 := by
            by_contra a2
            exact hC.alive x a2 a
          have a2 : reweight (F.K σ.1) (prob σ.2) σ.2 v x = 0 := by simp [reweight, a1]
          simp only [a, a.mono hsub, ite_true, sub_self, mul_zero, add_zero, a2]
          exact h0 x
        · by_cases b : F.Bad β s (F.nextState s β σ v).1 x
          · simp only [a, b, ite_true, ite_false, sub_zero, mul_one]
            linarith [h0 x, hC.re_le_κ v x]
          · have b' : ¬ F.Bad β s (insert v σ.1) x := b
            simp only [a, b, ite_false, sub_self, mul_zero, add_zero]
            simp only [nextState, b', ite_false]
            exact le_rfl
      refine (sum_le_sum fun x _ => h3 x).trans (le_of_eq ?_)
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_boole, sum_boole]
    linarith
  | some (0, x) =>
    simp only [stat, incr]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := multi_mono h0 (F.T4 x) coord3 h1
    linarith
  | some (1, x) =>
    simp only [stat, incr]
    by_cases a : F.Bad β s σ.1 x
    · simp [a, a.mono hsub]
    have h2 := Ctx.le_up3 hC x v h0 h1
    have h3 : 0 ≤ multi (F.nextState s β σ v).2 (F.T3 (insert v σ.1) x) coord2 :=
      multi_nonneg h0 _ _
    simp only [a, ite_false]
    rw [← add_div, add_sub_cancel]
    split_ifs
    · exact div_nonneg (h3.trans h2) (by positivity)
    · exact div_le_div_of_nonneg_right h2 (by positivity)
  | some (2, x) =>
    simp only [stat, incr]
    by_cases a : F.Bad β s σ.1 x
    · simp [a, a.mono hsub]
    have h2 := Ctx.le_up2 (F := F) (R := σ.1) x v h0 h1
    have h3 : 0 ≤ ∑ y ∈ F.N (insert v σ.1) x, (F.nextState s β σ v).2 y :=
      sum_nonneg fun y _ => h0 y
    simp only [a, ite_false]
    rw [← add_div, add_sub_cancel]
    split_ifs
    · exact div_nonneg (h3.trans h2) (by positivity)
    · exact div_le_div_of_nonneg_right h2 (by positivity)
  | some (3, x) =>
    simp only [stat, incr, nextState]
    rw [← add_div, add_sub_cancel]

lemma Inv.incr_moments (hP : Params 𝐧 s κ β θ lam) (hlam : 0 ≤ lam) {σ : Finset V × (V → ℝ)}
    (hC : F.Ctx s κ β θ σ.1 σ.2) (i : Option (Fin 4 × V)) :
    (∀ v, lam * incr F s β θ σ i v ≤ 1) ∧
      ∑ v, prob σ.2 v * incr F s β θ σ i v ≤ statDrift s κ β θ i ∧
      ∑ v, prob σ.2 v * incr F s β θ σ i v ^ 2 ≤ statVar s κ θ i := by
  classical
  have hn := hC.n_pos
  have hs' := hC.s1
  have hκ := hC.κ0
  have hβ := hC.β_pos
  have hθ := hC.θ_pos
  have hdiv : ∀ (g : V → ℝ) (a b : ℝ), ∑ v, prob σ.2 v * ((g v - a) / b) =
      (∑ v, prob σ.2 v * g v - a) / b := by
    intro g a b
    have : ∀ v, prob σ.2 v * ((g v - a) / b) = (prob σ.2 v * g v - prob σ.2 v * a) / b :=
      fun v => by ring
    simp only [this]
    rw [← sum_div, sum_sub_distrib, ← sum_mul, hC.prob_sum, one_mul]
  match i with
  | none =>
    simp only [incr, statDrift, statVar]
    obtain ⟨h1, h2⟩ := moments_of_abs_le (lam := lam) (s := s)
      (u := fun v => -(10 * (∑ x, reweight (F.K σ.1) (prob σ.2) σ.2 v x - ∑ x, σ.2 x)) / 𝐧)
      (U := 4000 * κ * s ^ 2 / 𝐧) hC.prob_nonneg hC.prob_sum hs' (fun v => by
        rw [abs_div, abs_neg, abs_mul, abs_of_pos hn, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        refine div_le_div_of_nonneg_right ?_ hn.le
        linarith [hC.abs_total v]) hP.vW
    refine ⟨h1, le_of_eq ?_, h2⟩
    have h3 : ∀ v, prob σ.2 v *
        (-(10 * (∑ x, reweight (F.K σ.1) (prob σ.2) σ.2 v x - ∑ x, σ.2 x)) / 𝐧) =
        prob σ.2 v * ((∑ x, reweight (F.K σ.1) (prob σ.2) σ.2 v x - ∑ x, σ.2 x) / (-𝐧 / 10)) :=
      fun v => by field_simp
    simp only [h3]
    rw [hdiv, hC.set_mean, sub_self, zero_div]
  | some (0, x) =>
    simp only [incr, statDrift, statVar]
    obtain ⟨h1, h2⟩ := moments_of_abs_le (lam := lam) (s := s)
      (u := fun v => (multi (reweight (F.K σ.1) (prob σ.2) σ.2 v) (F.T4 x) coord3 -
        multi σ.2 (F.T4 x) coord3) / 𝐧 ^ 2)
      (U := 6036 * κ ^ 3 * s ^ 2 / 𝐧) hC.prob_nonneg hC.prob_sum hs' (fun v => by
        rw [abs_div, abs_of_pos (by positivity : 0 < 𝐧 ^ 2), div_le_div_iff₀ (by positivity) hn]
        have := mul_le_mul_of_nonneg_right (hC.abs_four x v) hn.le
        linarith) hP.v4
    refine ⟨h1, ?_, h2⟩
    rw [hdiv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [hC.mean_four x]
  | some (1, x) =>
    simp only [incr, statDrift, statVar]
    by_cases a : F.Bad β s σ.1 x
    · simp only [a, ite_true, mul_zero, sum_const_zero]
      refine ⟨fun _ => zero_le_one, by positivity, ?_⟩
      norm_num
      positivity
    simp only [a, ite_false]
    obtain ⟨h1, h2⟩ := moments_of_abs_le (lam := lam) (s := s)
      (u := fun v => (Ctx.up3 F σ.1 σ.2 x v - multi σ.2 (F.T3 σ.1 x) coord2) / (𝐧 * s))
      (U := κ ^ 2 * (17624 * s ^ 3 + 3 * 𝐧) / (𝐧 * s)) hC.prob_nonneg hC.prob_sum hs' (fun v => by
        rw [abs_div, abs_of_pos (by positivity : 0 < 𝐧 * (s : ℝ))]
        exact div_le_div_of_nonneg_right (hC.up3_abs a v) (by positivity)) hP.v3
    refine ⟨h1, ?_, h2⟩
    rw [hdiv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [hC.up3_mean a]
  | some (2, x) =>
    simp only [incr, statDrift, statVar]
    by_cases a : F.Bad β s σ.1 x
    · simp only [a, ite_true, mul_zero, sum_const_zero]
      refine ⟨fun _ => zero_le_one, by positivity, ?_⟩
      norm_num
      positivity
    simp only [a, ite_false]
    have hA : 0 ≤ 180 * (200 * (s : ℝ) ^ 2 / 𝐧) * s ^ 2 := by positivity
    have hB : 0 ≤ 3 * κ * s := by positivity
    refine ⟨fun v => ?_, ?_, ?_⟩
    · have h1 : (Ctx.up2 F σ.1 σ.2 x v - ∑ y ∈ F.N σ.1 x, σ.2 y) / s ^ 2 ≤
          (180 * (200 * s ^ 2 / 𝐧) * s ^ 2 + 3 * κ * s) / s ^ 2 :=
        div_le_div_of_nonneg_right (hC.up2_upper a v) (by positivity)
      refine (mul_le_mul_of_nonneg_left h1 hlam).trans ?_
      set A := 180 * (200 * (s : ℝ) ^ 2 / 𝐧) * s ^ 2
      set B := 3 * κ * s
      have h2 : (lam * ((A + B) / s ^ 2)) ^ 2 ≤ 1 := by
        refine le_trans ?_ hP.v2
        have h3 : (lam * ((A + B) / s ^ 2)) ^ 2 = lam ^ 2 * ((A + B) ^ 2 / s ^ 4) := by
          field_simp
        rw [h3]
        have h4 : lam ^ 2 * ((A + B) ^ 2 / s ^ 4) ≤
            lam ^ 2 * (3 * (A ^ 2 + B ^ 2 + 2 * κ ^ 2 + 8 * κ ^ 3 * θ * s ^ 6 / 𝐧) / s ^ 4) := by
          gcongr
          have : 0 ≤ 8 * κ ^ 3 * θ * s ^ 6 / 𝐧 := by positivity
          nlinarith [sq_nonneg (A - B), sq_nonneg A, sq_nonneg B, sq_nonneg κ]
        exact h4.trans (le_mul_of_one_le_right (by positivity) hs')
      exact (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))).2
    · rw [hdiv]
      have h1 := hC.up2_mean a
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (s : ℝ)]
    · have h1 : ∀ v, prob σ.2 v * ((Ctx.up2 F σ.1 σ.2 x v - ∑ y ∈ F.N σ.1 x, σ.2 y) / s ^ 2) ^ 2 =
          prob σ.2 v * (Ctx.up2 F σ.1 σ.2 x v - ∑ y ∈ F.N σ.1 x, σ.2 y) ^ 2 / s ^ 4 := fun v => by
        field_simp
      simp only [h1]
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (hC.up2_sq a) (by positivity)
  | some (3, x) =>
    simp only [incr, statDrift, statVar]
    have h1 : ∀ v, ((F.P (insert v σ.1) x : ℝ) - F.P σ.1 x) / (θ * s ^ 6) ≤
        162 * s ^ 5 / (θ * s ^ 6) := by
      intro v
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h2 : #(insert v σ.1) ≤ s := (card_insert_le _ _).trans hC.card_lt
      have h3 : (F.P (insert v σ.1) x : ℝ) ≤ F.P σ.1 x + 162 * s ^ 5 := by
        exact_mod_cast P_insert_le (F := F) (x := x) hC.s_pos h2
      linarith
    have h0 : ∀ v, 0 ≤ ((F.P (insert v σ.1) x : ℝ) - F.P σ.1 x) / (θ * s ^ 6) := by
      intro v
      refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
      have : F.P σ.1 x ≤ F.P (insert v σ.1) x :=
        sum_le_sum fun u _ => Nat.pow_le_pow_left (cod_mono (subset_insert _ _) u) 2
      exact_mod_cast this
    have h2 : ∑ v, prob σ.2 v * (((F.P (insert v σ.1) x : ℝ) - F.P σ.1 x) / (θ * s ^ 6)) ≤
        (324 * (2 * κ / 𝐧) * s ^ 7 + 297 * s ^ 4) / (θ * s ^ 6) := by
      have h3 : ∀ v, prob σ.2 v * (((F.P (insert v σ.1) x : ℝ) - F.P σ.1 x) / (θ * s ^ 6)) =
          prob σ.2 v * ((F.P (insert v σ.1) x : ℝ) - F.P σ.1 x) / (θ * s ^ 6) := fun v => by ring
      simp only [h3]
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (sum_mul_P_insert_le hC.s_pos hC.card_lt.le hC.prob_nonneg
        hC.prob_sum hC.prob_le (by positivity)) (by positivity)
    refine ⟨fun v => (mul_le_mul_of_nonneg_left (h1 v) hlam).trans hP.u5, h2, ?_⟩
    refine le_trans (sum_le_sum fun v _ => ?_) (le_trans (le_of_eq (mul_sum _ _ _).symm)
      (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have := mul_le_mul_of_nonneg_left (h1 v) (mul_nonneg (hC.prob_nonneg v) (h0 v))
    linarith

/-- The greedy choice produces a conflict-free set of order `s`. -/
theorem exists_free (F : Conflict V) (hs : 1 ≤ s) (hP : Params 𝐧 s κ β θ lam)
    (hκ : (1 + 2 * haz V s) ^ s ≤ κ) (hlam : log (4 * 𝐧 + 1) + 1 ≤ lam) :
    ∃ R : Finset V, #R = s ∧ ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, ¬ F.Q a b c d := by
  classical
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hn : 0 < 𝐧 := by nlinarith [hP.large]
  have hκ0 : 0 < κ := by linarith [hP.κ_one]
  have hβ := hP.β_pos
  have hθ := hP.θ_pos
  have hlam0 : 0 ≤ lam := by linarith [log_nonneg (by linarith : 1 ≤ 4 * 𝐧 + 1)]
  have hcard : (Fintype.card (Option (Fin 4 × V)) : ℝ) = 4 * 𝐧 + 1 := by simp
  have hO : ∀ x, ¬ F.Bad β s ∅ x := by
    intro x
    have h1 : F.T3 ∅ x = ∅ := by simp [T3]
    simp only [Bad, O, h1, filter_empty, card_empty, sum_const_zero, Nat.cast_zero, not_lt]
    positivity
  have h0 : F.Inv s β 0 (∅, fun _ => 1) :=
    ⟨by simp, by simp, by simp, by simp, by simp, by simp, fun x _ => hO x⟩
  obtain ⟨σ, hσ⟩ := exists_run (V := V) (F.Inv s β) (F.stat s κ β θ) statMax (statDrift s κ β θ)
    (statVar s κ θ) lam s (∅, fun _ => 1) h0 (by rw [hcard]; exact hlam) (fun i => by
      match i with
      | none => exact le_rfl
      | some (0, x) => simp only [statDrift]; positivity
      | some (1, x) => simp only [statDrift]; positivity
      | some (2, x) => simp only [statDrift]; positivity
      | some (3, x) => simp only [statDrift]; positivity) (fun i => by
      match i with
      | none =>
        simp only [stat, statMax, statDrift, hO, filter_false, card_empty]
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_zero, mul_zero, add_zero]
        rw [neg_div, mul_div_assoc, div_self hn.ne']
        norm_num
      | some (0, x) =>
        simp only [stat, statMax, statDrift]
        have h1 : multi (fun _ => 1) (F.T4 x) coord3 / 𝐧 ^ 2 ≤ 3 := by
          rw [div_le_iff₀ (by positivity)]
          simp only [multi, prod_const_one, sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_T4_le (F := F) (x := x)
        linarith [hP.d4]
      | some (1, x) =>
        have h1 : F.T3 ∅ x = ∅ := by simp [T3]
        simp only [stat, statMax, statDrift, hO, ite_false, h1, multi, sum_empty, zero_div]
        linarith [hP.d3]
      | some (2, x) =>
        have h1 : F.N ∅ x = ∅ := by simp [N]
        simp only [stat, statMax, statDrift, hO, ite_false, h1, sum_empty, zero_div]
        rw [mul_div_cancel₀ _ (by positivity)]
        norm_num
      | some (3, x) =>
        have h1 : ∀ y, F.N ∅ y = ∅ := fun y => by simp [N]
        simp only [stat, statMax, statDrift, P, cod, h1]
        simp only [inter_self, card_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sum_const_zero, Nat.cast_zero, zero_div]
        linarith [hP.d5]) (fun i => by
      match i with
      | none => exact hP.vW
      | some (0, x) => exact hP.v4
      | some (1, x) => exact hP.v3
      | some (2, x) => exact hP.v2
      | some (3, x) => exact hP.v5) (fun t ht σ hσ hF => by
      have hC := hσ.ctx hs hP hκ ht hF
      refine ⟨prob σ.2, F.nextState s β σ, incr F s β θ σ, hC.prob_nonneg, hC.prob_sum,
        fun v hv => hσ.next hC hv, fun i => ?_⟩
      obtain ⟨h1, h2, h3⟩ := Inv.incr_moments hP hlam0 hC i
      exact ⟨fun v _ => Inv.stat_next hC i v, fun v _ => h1 v, h2, h3⟩)
  exact ⟨σ.1, hσ.card, hσ.free⟩

end Conflict

end LaneMorrisonIsolated
