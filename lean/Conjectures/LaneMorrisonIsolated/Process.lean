import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Two tools for the random greedy choice

`exists_run` finds a run of a random process along which finitely many statistics stay below their
expected values plus one.  It uses an exponential potential instead of a probability space.

The second part concerns a reweighting step.  A random element `v` kills the elements `x` with
`x ∈ K v`, and the surviving weights are divided by their survival probabilities.  Every weight
keeps its mean, and sums of products of weights grow only through simultaneous killing.
-/

namespace LaneMorrisonIsolated

open Finset Real

lemma exp_le_one_add_sq {x : ℝ} (hx : x ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by
  rcases le_total (-1) x with h | h
  · have h1 := abs_exp_sub_one_sub_id_le (abs_le.2 ⟨h, hx⟩)
    have := (abs_le.1 h1).2
    linarith
  · have h1 : exp x ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith

theorem exists_run {σ ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V] (inv : ℕ → σ → Prop)
    (F : ι → σ → ℝ) (M d vv : ι → ℝ) (lam : ℝ) (S : ℕ) (s₀ : σ) (h0 : inv 0 s₀)
    (hlam : log (Fintype.card ι) + 1 ≤ lam) (hd : ∀ i, 0 ≤ d i)
    (hM : ∀ i, F i s₀ + S * d i + 1 ≤ M i) (hvv : ∀ i, lam ^ 2 * vv i * S ≤ 1)
    (step : ∀ t < S, ∀ s, inv t s → (∀ i, F i s ≤ M i) →
      ∃ (p : V → ℝ) (next : V → σ) (u : ι → V → ℝ), (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
        (∀ v, 0 < p v → inv (t + 1) (next v)) ∧
        ∀ i, (∀ v, 0 < p v → F i (next v) ≤ F i s + u i v) ∧ (∀ v, 0 < p v → lam * u i v ≤ 1) ∧
          ∑ v, p v * u i v ≤ d i ∧ ∑ v, p v * u i v ^ 2 ≤ vv i) :
    ∃ s, inv S s := by
  have hι : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlam1 : 1 ≤ lam := by linarith [log_nonneg hι]
  -- the potential
  let Φ : ℕ → σ → ℝ := fun t s => ∑ i, exp (lam * (F i s - F i s₀ - t * d i) - t * (lam ^ 2 * vv i))
  suffices ∀ t ≤ S, ∃ s, inv t s ∧ Φ t s ≤ Fintype.card ι by
    obtain ⟨s, hs, -⟩ := this S le_rfl
    exact ⟨s, hs⟩
  intro t
  induction t with
  | zero => exact fun _ => ⟨s₀, h0, by simp [Φ]⟩
  | succ t ih =>
    intro ht
    obtain ⟨s, hs, hΦ⟩ := ih (by omega)
    have htS : (t : ℝ) ≤ S := by exact_mod_cast (by omega : t ≤ S)
    have hF : ∀ i, F i s ≤ M i := by
      intro i
      have h1 : exp (lam * (F i s - F i s₀ - t * d i) - t * (lam ^ 2 * vv i)) ≤ Fintype.card ι :=
        (single_le_sum (f := fun i => exp (lam * (F i s - F i s₀ - t * d i) - t * (lam ^ 2 * vv i)))
          (fun _ _ => (exp_pos _).le) (mem_univ i)).trans hΦ
      have h2 := (le_log_iff_exp_le (by linarith)).2 h1
      have h3 : (t : ℝ) * (lam ^ 2 * vv i) ≤ 1 := by
        rcases le_total 0 (lam ^ 2 * vv i) with h | h
        · have := mul_le_mul_of_nonneg_right htS h
          linarith [hvv i]
        · nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
      have h4 : lam * (F i s - F i s₀ - t * d i) ≤ lam * 1 := by linarith
      have h5 := le_of_mul_le_mul_left h4 (by linarith)
      have h6 := mul_le_mul_of_nonneg_right htS (hd i)
      linarith [hM i]
    obtain ⟨p, next, u, hp0, hp1, hinv, hu⟩ := step t (by omega) s hs hF
    have hmean : ∑ v, p v * Φ (t + 1) (next v) ≤ Φ t s := by
      simp only [Φ, mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hu i
      set E := exp (lam * (F i s - F i s₀ - t * d i) - t * (lam ^ 2 * vv i)) with hE
      set D := exp (-(lam * d i + lam ^ 2 * vv i)) with hD
      have h5 : ∀ v, p v * exp (lam * (F i (next v) - F i s₀ - (t + 1 : ℕ) * d i) -
          (t + 1 : ℕ) * (lam ^ 2 * vv i)) ≤
          E * D * (p v * (1 + lam * u i v + (lam * u i v) ^ 2)) := by
        intro v
        rcases (hp0 v).eq_or_lt with h | h
        · simp [← h]
        have h6 : exp (lam * (F i (next v) - F i s₀ - (t + 1 : ℕ) * d i) -
            (t + 1 : ℕ) * (lam ^ 2 * vv i)) ≤ E * D * exp (lam * u i v) := by
          rw [hE, hD, ← exp_add, ← exp_add]
          apply exp_le_exp.2
          push_cast
          nlinarith [h1 v h]
        have h7 := exp_le_one_add_sq (h2 v h)
        calc _ ≤ p v * (E * D * exp (lam * u i v)) := mul_le_mul_of_nonneg_left h6 h.le
          _ ≤ p v * (E * D * (1 + lam * u i v + (lam * u i v) ^ 2)) := by gcongr
          _ = _ := by ring
      refine (sum_le_sum fun v _ => h5 v).trans ?_
      rw [← mul_sum]
      have h8 : ∑ v, p v * (1 + lam * u i v + (lam * u i v) ^ 2) =
          1 + lam * ∑ v, p v * u i v + lam ^ 2 * ∑ v, p v * u i v ^ 2 := by
        have h9 : ∀ v, p v * (1 + lam * u i v + (lam * u i v) ^ 2) =
            p v + lam * (p v * u i v) + lam ^ 2 * (p v * u i v ^ 2) := fun v => by ring
        simp only [h9, sum_add_distrib, ← mul_sum, hp1]
      have h9 : ∑ v, p v * (1 + lam * u i v + (lam * u i v) ^ 2) ≤
          exp (lam * d i + lam ^ 2 * vv i) := by
        rw [h8]
        have := add_one_le_exp (lam * d i + lam ^ 2 * vv i)
        have a1 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ lam)
        have a2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg lam)
        linarith
      calc E * D * _ ≤ E * D * exp (lam * d i + lam ^ 2 * vv i) := by gcongr
        _ = E := by rw [mul_assoc, hD, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    -- some choice of positive probability does not increase the potential
    by_contra hno
    push Not at hno
    have h1 : ∀ v, p v * Fintype.card ι ≤ p v * Φ (t + 1) (next v) := by
      intro v
      rcases (hp0 v).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hno _ (hinv v h)).le h.le
    obtain ⟨v, -, hv⟩ : ∃ v ∈ (univ : Finset V), 0 < p v := by
      by_contra h
      push Not at h
      have := sum_nonpos h
      linarith
    have h2 : ∑ v, p v * (Fintype.card ι : ℝ) < ∑ v, p v * Φ (t + 1) (next v) :=
      sum_lt_sum (fun v _ => h1 v)
        ⟨v, mem_univ _, mul_lt_mul_of_pos_left (hno _ (hinv v hv)) hv⟩
    rw [← sum_mul, hp1, one_mul] at h2
    linarith

section Reweight

variable {V : Type*} [Fintype V] [DecidableEq V] (K : V → Finset V) (p w : V → ℝ)

/-- The probability that `x` is killed. -/
noncomputable def hazard (x : V) : ℝ := ∑ v, if x ∈ K v then p v else 0

/-- The weights after the choice of `v`. -/
noncomputable def reweight (v x : V) : ℝ := if x ∈ K v then 0 else w x / (1 - hazard K p x)

variable {K p w}

lemma hazard_nonneg (hp : ∀ v, 0 ≤ p v) (x : V) : 0 ≤ hazard K p x :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hp v]

variable {H : ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hw : ∀ x, 0 ≤ w x)
  (hH : ∀ x, w x ≠ 0 → hazard K p x ≤ H) (hH1 : H ≤ 1 / 2)

include hw hH hH1 in
lemma reweight_nonneg (v x : V) : 0 ≤ reweight K p w v x := by
  unfold reweight
  split_ifs
  · exact le_rfl
  · by_cases h : w x = 0
    · simp [h]
    · exact div_nonneg (hw x) (by linarith [hH x h])

include hp hw hH hH1 in
lemma reweight_le (v x : V) : reweight K p w v x ≤ (1 + 2 * H) * w x := by
  by_cases h : w x = 0
  · simp [reweight, h]
  have h1 := hH x h
  have h2 := hazard_nonneg (K := K) hp x
  have h3 := hw x
  unfold reweight
  split_ifs
  · exact mul_nonneg (by linarith) h3
  · rw [div_le_iff₀ (by linarith)]
    have h4 : 1 ≤ (1 + 2 * H) * (1 - hazard K p x) := by nlinarith
    nlinarith

include hp1 hH hH1 in
/-- Every weight keeps its mean. -/
lemma sum_mul_reweight (x : V) : ∑ v, p v * reweight K p w v x = w x := by
  by_cases h : w x = 0
  · simp [reweight, h]
  have h1 := hH x h
  have h2 : ∀ v, p v * reweight K p w v x =
      (p v - if x ∈ K v then p v else 0) * (w x / (1 - hazard K p x)) := by
    intro v
    unfold reweight
    split_ifs <;> ring
  simp only [h2]
  rw [← sum_mul, sum_sub_distrib, hp1]
  change (1 - hazard K p x) * _ = _
  have : 1 - hazard K p x ≠ 0 := by linarith
  field_simp

variable {J ι : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] in
lemma one_sub_sum_le_prod {a : J → ℝ} (s : Finset J) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) :
    1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have h2 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      prod_le_one₀ (fun i _ => by linarith [h1 i]) fun i _ => by linarith [h0 i]
    nlinarith [h0 j, h1 j]

/-- The probability that two of the coordinates are killed together. -/
noncomputable def overlap (K : V → Finset V) (p : V → ℝ) (e : J → V) : ℝ :=
  ∑ j, ∑ j' ∈ univ.erase j, ∑ v, if e j ∈ K v ∧ e j' ∈ K v then p v else 0

include hp hw hH in
lemma prod_reweight_le (hJ : Fintype.card J * H ≤ 1 / 2) (hH0 : 0 ≤ H) (v : V) (e : J → V) :
    ∏ j, reweight K p w v (e j) ≤ (1 + 2 * (Fintype.card J * H)) * ∏ j, w (e j) := by
  by_cases h : ∃ j, w (e j) = 0
  · obtain ⟨j, hj⟩ := h
    rw [prod_eq_zero (mem_univ j) (by simp [reweight, hj]), prod_eq_zero (mem_univ j) hj, mul_zero]
  push Not at h
  have hJ1 : ∀ j : J, H ≤ 1 / 2 := by
    intro j
    have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
    nlinarith
  have h0 : ∀ j, 0 ≤ hazard K p (e j) := fun j => hazard_nonneg hp _
  have h1 : ∀ j, hazard K p (e j) ≤ H := fun j => hH _ (h j)
  have h2 : 1 - Fintype.card J * H ≤ ∏ j, (1 - hazard K p (e j)) := by
    refine le_trans ?_ (one_sub_sum_le_prod univ h0 fun j => by linarith [h1 j, hJ1 j])
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => h1 j
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  have hm : 0 ≤ ∏ j, w (e j) := prod_nonneg fun j _ => hw _
  calc ∏ j, reweight K p w v (e j) ≤ ∏ j, w (e j) / (1 - hazard K p (e j)) := by
        refine prod_le_prod₀ (fun j _ => reweight_nonneg hw hH (hJ1 j) _ _) fun j _ => ?_
        unfold reweight
        split_ifs
        · exact div_nonneg (hw _) (by linarith [h1 j, hJ1 j])
        · exact le_rfl
    _ = (∏ j, w (e j)) / ∏ j, (1 - hazard K p (e j)) := prod_div_distrib _ _
    _ ≤ _ := by
        rw [div_le_iff₀ (by linarith)]
        have h3 : 1 ≤ (1 + 2 * (Fintype.card J * H)) * ∏ j, (1 - hazard K p (e j)) := by
          have : 0 ≤ Fintype.card J * H := by positivity
          nlinarith
        nlinarith

omit [DecidableEq J] in
include hp hw hH in
lemma le_prod_reweight (hJ : Fintype.card J * H ≤ 1 / 2) (v : V) (e : J → V) :
    ∏ j, w (e j) - (∏ j, w (e j)) * #{j | e j ∈ K v} ≤ ∏ j, reweight K p w v (e j) := by
  have hJ1 : ∀ j : J, 0 ≤ H → H ≤ 1 / 2 := by
    intro j hH0
    have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
    nlinarith
  have hm : 0 ≤ ∏ j, w (e j) := prod_nonneg fun j _ => hw _
  by_cases h : ∃ j, w (e j) = 0
  · obtain ⟨j, hj⟩ := h
    have h1 : ∏ j, w (e j) = 0 := prod_eq_zero (mem_univ j) hj
    have h2 : ∏ j, reweight K p w v (e j) = 0 := prod_eq_zero (mem_univ j) (by simp [reweight, hj])
    simp [h1, h2]
  push Not at h
  have hr : ∀ j, 0 ≤ reweight K p w v (e j) := fun j =>
    reweight_nonneg hw hH (hJ1 j ((hazard_nonneg hp _).trans (hH _ (h j)))) _ _
  by_cases hk : ∃ j, e j ∈ K v
  · obtain ⟨j, hj⟩ := hk
    have h1 : (1 : ℝ) ≤ #{j | e j ∈ K v} := by
      exact_mod_cast card_pos.2 ⟨j, by simpa using hj⟩
    have h2 : 0 ≤ ∏ j, reweight K p w v (e j) := prod_nonneg fun j _ => hr j
    nlinarith
  · push Not at hk
    have h1 : ({j | e j ∈ K v} : Finset J) = ∅ := filter_eq_empty_iff.2 fun j _ => hk j
    rw [h1, card_empty, Nat.cast_zero, mul_zero, sub_zero]
    refine prod_le_prod₀ (fun j _ => hw _) fun j _ => ?_
    have h2 := hazard_nonneg (K := K) hp (e j)
    have h3 := hH _ (h j)
    have h4 := hJ1 j (h2.trans h3)
    unfold reweight
    rw [ite_eq_right (hk j), le_div_iff₀ (by linarith)]
    nlinarith [hw (e j)]

include hp hp1 hw hH in
/-- Products of weights grow in the mean only through simultaneous killing. -/
lemma sum_mul_prod_reweight (hJ : Fintype.card J * H ≤ 1 / 2) (e : J → V) :
    ∑ v, p v * ∏ j, reweight K p w v (e j) ≤ (∏ j, w (e j)) * (1 + 2 * overlap K p e) := by
  have hm : 0 ≤ ∏ j, w (e j) := prod_nonneg fun j _ => hw _
  have hov : 0 ≤ overlap K p e := sum_nonneg fun j _ => sum_nonneg fun j' _ => sum_nonneg fun v _ =>
    by split_ifs <;> simp [hp v]
  by_cases h : ∃ j, w (e j) = 0
  · obtain ⟨j, hj⟩ := h
    have : ∀ v, ∏ j, reweight K p w v (e j) = 0 := fun v =>
      prod_eq_zero (mem_univ j) (by simp [reweight, hj])
    simp only [this, mul_zero, sum_const_zero]
    positivity
  push Not at h
  have h0 : ∀ j, 0 ≤ hazard K p (e j) := fun j => hazard_nonneg hp _
  have h1 : ∀ j, hazard K p (e j) ≤ H := fun j => hH _ (h j)
  have hJ1 : ∀ j : J, H ≤ 1 / 2 := by
    intro j
    have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
    nlinarith [(h0 j).trans (h1 j)]
  set P := ∏ j, (1 - hazard K p (e j)) with hP
  have h2 : 1 - ∑ j, hazard K p (e j) ≤ P :=
    one_sub_sum_le_prod univ h0 fun j => by linarith [h1 j, hJ1 j]
  have h2' : 1 / 2 ≤ P := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => h1 j
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  -- the indicator that nothing is killed
  have h3 : ∀ v, ∏ j, reweight K p w v (e j) =
      (∏ j, w (e j)) / P * if ∃ j, e j ∈ K v then 0 else 1 := by
    intro v
    by_cases hk : ∃ j, e j ∈ K v
    · obtain ⟨j, hj⟩ := hk
      rw [prod_eq_zero (mem_univ j) (by simp [reweight, hj]), ite_eq_left ⟨j, hj⟩, mul_zero]
    · rw [ite_eq_right hk, mul_one, hP, ← prod_div_distrib]
      push Not at hk
      exact prod_congr rfl fun j _ => by simp [reweight, hk j]
  have h4 : ∀ v, (if ∃ j, e j ∈ K v then (0 : ℝ) else 1) ≤
      1 - ∑ j, (if e j ∈ K v then 1 else 0) +
      ∑ j, ∑ j' ∈ univ.erase j, if e j ∈ K v ∧ e j' ∈ K v then 1 else 0 := by
    intro v
    have hin : ∀ j, ∑ j' ∈ univ.erase j, (if e j ∈ K v ∧ e j' ∈ K v then (1 : ℝ) else 0) =
        if e j ∈ K v then (#{j | e j ∈ K v} : ℝ) - 1 else 0 := by
      intro j
      split_ifs with hj
      · simp only [hj, true_and, sum_boole]
        rw [filter_erase, card_erase_of_mem (by simpa using hj), Nat.cast_sub, Nat.cast_one]
        exact card_pos.2 ⟨j, by simpa using hj⟩
      · simp [hj]
    simp only [hin]
    rw [← sum_filter, ← sum_filter, sum_const, sum_const]
    simp only [nsmul_eq_mul, mul_one]
    split_ifs with hk
    · obtain ⟨j, hj⟩ := hk
      nlinarith [sq_nonneg ((#{j | e j ∈ K v} : ℝ) - 1)]
    · push Not at hk
      have h1 : ({j | e j ∈ K v} : Finset J) = ∅ := filter_eq_empty_iff.2 fun j _ => hk j
      simp [h1]
  have h5 : ∑ v, p v * (if ∃ j, e j ∈ K v then (0 : ℝ) else 1) ≤
      1 - ∑ j, hazard K p (e j) + overlap K p e := by
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h4 v) (hp v)).trans (le_of_eq ?_)
    simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, hp1, mul_sum]
    congr 1
    · congr 1
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by split_ifs <;> simp
    · unfold overlap
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j' _ => sum_congr rfl fun v _ => by split_ifs <;> simp
  calc ∑ v, p v * ∏ j, reweight K p w v (e j)
      = (∏ j, w (e j)) / P * ∑ v, p v * (if ∃ j, e j ∈ K v then (0 : ℝ) else 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by rw [h3]; ring
    _ ≤ (∏ j, w (e j)) / P * (P * (1 + 2 * overlap K p e)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hm (by linarith))
        nlinarith
    _ = _ := by
        have : P ≠ 0 := by linarith
        field_simp

/-- The sum over `s` of the products of the weights at `e i j`. -/
def multi (w : V → ℝ) (s : Finset ι) (e : ι → J → V) : ℝ := ∑ i ∈ s, ∏ j, w (e i j)

variable (s : Finset ι) (e : ι → J → V)

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
include hw in
lemma multi_nonneg : 0 ≤ multi w s e := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
include hw in
lemma multi_mono {w' : V → ℝ} (h : ∀ x, w x ≤ w' x) : multi w s e ≤ multi w' s e :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun _ _ => hw _) fun _ _ => h _

include hp hw hH in
lemma multi_reweight_le (hJ : Fintype.card J * H ≤ 1 / 2) (hH0 : 0 ≤ H) (v : V) :
    multi (reweight K p w v) s e ≤ (1 + 2 * (Fintype.card J * H)) * multi w s e := by
  unfold multi
  rw [mul_sum]
  exact sum_le_sum fun i _ => prod_reweight_le hp hw hH hJ hH0 v (e i)

variable {κ : ℝ} (hκ : ∀ x, w x ≤ κ)

include hw hκ in
omit [Fintype V] [DecidableEq V] [DecidableEq J] in
lemma prod_le_pow (i : ι) : ∏ j, w (e i j) ≤ κ ^ Fintype.card J := by
  refine (prod_le_prod₀ (fun j _ => hw _) fun j _ => hκ _).trans (le_of_eq ?_)
  simp

omit [DecidableEq J] in
include hp hw hH hκ in
lemma le_multi_reweight (hJ : Fintype.card J * H ≤ 1 / 2) (hκ0 : 0 ≤ κ) (v : V) {l : ℝ}
    (hl : ∀ j, (#{i ∈ s | e i j ∈ K v} : ℝ) ≤ l) :
    multi w s e - κ ^ Fintype.card J * (Fintype.card J * l) ≤ multi (reweight K p w v) s e := by
  have h1 : multi w s e - ∑ i ∈ s, κ ^ Fintype.card J * (#{j | e i j ∈ K v} : ℝ) ≤
      multi (reweight K p w v) s e := by
    unfold multi
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => le_trans ?_ (le_prod_reweight hp hw hH hJ v (e i))
    have := mul_le_mul_of_nonneg_right (prod_le_pow hw e hκ i)
      (Nat.cast_nonneg (α := ℝ) #{j | e i j ∈ K v})
    linarith
  have h2 : ∑ i ∈ s, (#{j | e i j ∈ K v} : ℝ) ≤ Fintype.card J * l := by
    have h3 : ∑ i ∈ s, (#{j | e i j ∈ K v} : ℝ) = ∑ j, (#{i ∈ s | e i j ∈ K v} : ℝ) := by
      simp only [← sum_boole]
      exact sum_comm
    rw [h3]
    refine (sum_le_sum fun j _ => hl j).trans (le_of_eq ?_)
    simp
  rw [← mul_sum] at h1
  have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hκ0 (Fintype.card J))
  linarith

include hp hp1 hw hH hκ in
lemma sum_mul_multi_reweight (hJ : Fintype.card J * H ≤ 1 / 2) (hκ0 : 0 ≤ κ) {o : ℝ}
    (ho : ∀ j j', j ≠ j' → ∑ v, p v * (#{i ∈ s | e i j ∈ K v ∧ e i j' ∈ K v} : ℝ) ≤ o)
    (ho0 : 0 ≤ o) :
    ∑ v, p v * multi (reweight K p w v) s e ≤
      multi w s e + 2 * κ ^ Fintype.card J * ((Fintype.card J : ℝ) ^ 2 * o) := by
  have h1 : ∑ v, p v * multi (reweight K p w v) s e ≤
      ∑ i ∈ s, (∏ j, w (e i j) + κ ^ Fintype.card J * (2 * overlap K p (e i))) := by
    unfold multi
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i _ => (sum_mul_prod_reweight hp hp1 hw hH hJ (e i)).trans ?_
    rw [mul_add, mul_one]
    have hov : 0 ≤ overlap K p (e i) := sum_nonneg fun j _ => sum_nonneg fun j' _ =>
      sum_nonneg fun v _ => by split_ifs <;> simp [hp v]
    have := mul_le_mul_of_nonneg_right (prod_le_pow hw e hκ i)
      (by positivity : 0 ≤ 2 * overlap K p (e i))
    linarith
  refine h1.trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h2 : ∑ i ∈ s, overlap K p (e i) ≤ (Fintype.card J : ℝ) ^ 2 * o := by
    unfold overlap
    rw [sum_comm]
    have h3 : ∀ j, ∑ i ∈ s, ∑ j' ∈ univ.erase j, ∑ v,
        (if e i j ∈ K v ∧ e i j' ∈ K v then p v else 0) ≤ Fintype.card J * o := by
      intro j
      rw [sum_comm]
      have h4 : ∀ j' ∈ univ.erase j, ∑ i ∈ s, ∑ v,
          (if e i j ∈ K v ∧ e i j' ∈ K v then p v else 0) ≤ o := by
        intro j' hj'
        refine le_trans (le_of_eq ?_) (ho j j' (ne_of_mem_erase hj').symm)
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      refine (sum_le_sum h4).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ ho0
      exact_mod_cast (card_erase_le).trans (card_univ (α := J)).le
    refine (sum_le_sum fun j _ => h3 j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  have h5 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hκ0 (Fintype.card J))
  unfold multi
  linarith

end Reweight

end LaneMorrisonIsolated
