module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Exponential.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

/-! The exponential-moment argument for bounded independent sums.
    The weights and the supports of the statistics are explicit. -/

@[expose] public section
open Finset Real
open scoped Classical

noncomputable section
namespace Erdos66
variable {Ω I V : Type*}

theorem exp_chord (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    exp (t*x) ≤ 1 + (exp t - 1) * x := by
  have h : 1 ≤ (1-x) * exp (-(t*x)) + x * exp (t - t*x) := by
    calc
      (1 : ℝ) = (1-x) * (-(t*x)+1) + x * (t - t*x + 1) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) (sub_nonneg.mpr hx.2))
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) hx.1)
  rw [exp_neg, exp_sub, ← one_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    le_div_iff₀ (exp_pos _)] at h
  linarith

theorem exponential_one_bound {s : Finset Ω} {w F : Ω → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    {B : ℝ} (hb : 0 < B) (hf : ∀ x ∈ s, F x ∈ Set.Icc (0 : ℝ) B) (t : ℝ) :
    (∑ x ∈ s, w x * exp (t * (F x / B))) ≤
      exp ((exp t - 1) * ((∑ x ∈ s, w x * F x) / B)) := by
  calc
    _ ≤ ∑ x ∈ s, w x * (1 + (exp t - 1) * (F x / B)) := by
      exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (exp_chord t
        ⟨div_nonneg (hf x hx).1 hb.le, (div_le_one hb).mpr (hf x hx).2⟩) (hw x hx)
    _ = (exp t - 1) * ((∑ x ∈ s, w x * F x) / B) + 1 := by
      simp only [mul_add, mul_one, sum_add_distrib, hs]
      rw [add_comm, sum_div, mul_sum]
      congr 1
      exact sum_congr rfl fun x _ ↦ by ring
    _ ≤ _ := add_one_le_exp _

/-- Only the factorisation of the exponential moment is needed. -/
theorem bounded_sum_tail {s : Finset Ω} {w : Ω → ℝ} {J : Finset I} {F : I → Ω → ℝ}
    {B : ℝ} (hb : 0 < B)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hf : ∀ i ∈ J, ∀ x ∈ s, F i x ∈ Set.Icc (0 : ℝ) B) (t a : ℝ)
    (hfactor : (∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B))) =
      ∏ i ∈ J, ∑ x ∈ s, w x * exp (t * (F i x / B))) :
    eventMass s w (fun x ↦ a ≤ t * ((∑ i ∈ J, F i x) / B)) ≤
      exp ((exp t - 1) * ((∑ i ∈ J, ∑ x ∈ s, w x * F i x) / B) - a) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ ∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B)) := by
      rw [eventMass, sum_filter, sum_mul]
      refine sum_le_sum fun x hx ↦ ?_
      rw [← exp_sum, ← mul_sum, ← sum_div]
      split_ifs with he
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (hw x hx)
      · rw [zero_mul]
        exact mul_nonneg (hw x hx) (exp_pos _).le
    _ = _ := hfactor
    _ ≤ _ := by
      rw [sum_div, mul_sum, exp_sum]
      exact prod_le_prod₀ (fun i _ ↦ sum_nonneg fun x hx ↦
        mul_nonneg (hw x hx) (exp_pos _).le)
        fun i hi ↦ exponential_one_bound hw hs hb (hf i hi) t

theorem bernoulli_sum_tail {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i)) {B : ℝ} (hb : 0 < B)
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) B) (t a : ℝ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ a ≤ t * ((∑ i ∈ J, F i x) / B)) ≤
      exp ((exp t - 1) * ((∑ i ∈ J, bernoulliMean U p (F i)) / B) - a) := by
  refine bounded_sum_tail hb (bernoulli_law U p hp).nonneg
    (bernoulli_total U p) hf t a ?_
  apply bernoulli_product p J S (fun i x ↦ exp (t * (F i x / B))) hs hd
  intro i hi x y h
  dsimp only
  rw [hl i hi x y h]


/-- If the proposed threshold is at least exp(t) times the mean,
the exponent is at most (1-t) z/B. This also covers mean zero. -/
theorem bounded_upper_tail {s : Finset Ω} {w : Ω → ℝ} {J : Finset I} {F : I → Ω → ℝ}
    {B : ℝ} (hb : 0 < B)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hf : ∀ i ∈ J, ∀ x ∈ s, F i x ∈ Set.Icc (0 : ℝ) B)
    {t z : ℝ} (ht : 0 ≤ t)
    (hz : exp t * (∑ i ∈ J, ∑ x ∈ s, w x * F i x) ≤ z)
    (hfactor : (∑ x ∈ s, w x * ∏ i ∈ J, exp (t * (F i x / B))) =
      ∏ i ∈ J, ∑ x ∈ s, w x * exp (t * (F i x / B))) :
    eventMass s w (fun x ↦ z ≤ ∑ i ∈ J, F i x) ≤ exp ((1 - t) * (z / B)) := by
  apply le_trans _ ((bounded_sum_tail hb hw hs hf t (t * (z / B)) hfactor).trans ?_)
  · exact eventMass_mono hw fun _ _ hx ↦
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hb.le) ht
  · have h0 : 0 ≤ ∑ i ∈ J, ∑ x ∈ s, w x * F i x :=
      sum_nonneg fun i hi ↦ sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hf i hi x hx).1
    rw [exp_le_exp, sub_mul (1 : ℝ), one_mul]
    refine sub_le_sub ?_ le_rfl
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hb.le

theorem bernoulli_upper_tail {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i)) {B : ℝ} (hb : 0 < B)
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) B)
    {t z : ℝ} (ht : 0 ≤ t) (hz : exp t * (∑ i ∈ J, bernoulliMean U p (F i)) ≤ z) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ z ≤ ∑ i ∈ J, F i x) ≤ exp ((1 - t) * (z / B)) := by
  refine bounded_upper_tail hb (bernoulli_law U p hp).nonneg
    (bernoulli_total U p) hf ht hz ?_
  apply bernoulli_product p J S (fun i x ↦ exp (t * (F i x / B))) hs hd
  intro i hi x y h
  dsimp only
  rw [hl i hi x y h]

/-- A two-sided estimate for the weight-one part of the column sum. -/
theorem bernoulli_deviation {U : Finset V} {p : V → ℝ} (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    {J : Finset I} {F : I → Finset V → ℝ} {S : I → Finset V}
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    (hl : ∀ i ∈ J, usesOnly (S i) (F i))
    (hf : ∀ i ∈ J, ∀ x ∈ U.powerset, F i x ∈ Set.Icc (0 : ℝ) 1)
    {t z μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ = ∑ i ∈ J, bernoulliMean U p (F i)) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun x ↦ z ≤ |(∑ i ∈ J, F i x) - μ|) ≤
      2 * exp (t^2 * μ - t*z) := by
  have hw := (bernoulli_law U p hp).nonneg
  have h0 : 0 ≤ μ := by
    rw [hμ]
    exact sum_nonneg fun i hi ↦ sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (hf i hi x hx).1
  let X (x : Finset V) := ∑ i ∈ J, F i x
  have hdir (u : ℝ) (hu : |u| ≤ 1) (hu' : u^2 = t^2) :
      eventMass U.powerset (bernoulliWeight U p)
        (fun x ↦ t*z ≤ u * (X x - μ)) ≤ exp (t^2 * μ - t*z) := by
    have h := bernoulli_sum_tail hp hs hd hl one_pos hf u (t*z + u*μ)
    simp only [div_one, ← hμ] at h
    refine (eventMass_mono hw ?_).trans (h.trans ?_)
    · intro x _ hx
      change t*z ≤ u * (X x - μ) at hx
      change t*z + u*μ ≤ u * X x
      linarith
    · apply exp_le_exp.mpr
      have hbound := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hu)
      rw [hu'] at hbound
      linarith [mul_le_mul_of_nonneg_right hbound h0]
  have ht' : |t| ≤ 1 := (abs_of_nonneg ht.1).le.trans ht.2
  have hu := hdir t ht' rfl
  have hl' := hdir (-t) (by simpa using ht') (neg_sq t)
  rw [two_mul]
  refine (eventMass_mono hw ?_).trans ((eventMass_or hw _ _).trans (add_le_add hu hl'))
  intro x _ hx
  change z ≤ |X x - μ| at hx
  have hh := mul_le_mul_of_nonneg_left hx ht.1
  rcases le_total 0 (X x - μ) with h | h
  · left
    rwa [abs_of_nonneg h] at hh
  · right
    rwa [abs_of_nonpos h, mul_neg, ← neg_mul] at hh

end Erdos66
