import Conjectures.NonpowerWordPhases
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entropy equality for the letter partition of a Féray phase array.
All logarithms are real natural logarithms, with zero weighted terms at zero mass. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {I C : Type*} [Fintype I] [Fintype C]

/-- Assemble one row from the true letters of the first and the false letters of the second. -/
def splice (w : I → Bool) (u v : I → C) : I → C :=
  fun i => if w i then u i else v i

/-- The mass law from splicing two independent rows. -/
def rejoin (p : (I → C) → ℝ) (w : I → Bool) (z : I → C) : ℝ :=
  ∑ u, ∑ v, if splice w u v = z then p u * p v else 0

theorem rejoin_expect (p : (I → C) → ℝ) (w : I → Bool) (f : (I → C) → ℝ) :
    ∑ z, rejoin p w z * f z = ∑ u, ∑ v, p u * p v * f (splice w u v) := by
  simp only [rejoin, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [ite_mul]

theorem total_rejoin {p : (I → C) → ℝ} (hp : totalMass p = 1) (w : I → Bool) :
    totalMass (rejoin p w) = 1 := by
  unfold totalMass at *
  have h := rejoin_expect p w (fun _ => 1)
  simpa only [mul_one, ← Finset.mul_sum, hp] using h

omit [Fintype I] [Fintype C] in
private theorem splice_match (w : I → Bool) (s : Finset I) (x u v : I → C) :
    (∀ i ∈ s, splice w u v i = x i) ↔
      (∀ i ∈ s.filter (fun i => w i = true), u i = x i) ∧
      (∀ i ∈ s.filter (fun i => w i = false), v i = x i) := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hs, hw⟩ := mem_filter.mp hi
      simpa [splice, hw] using h i hs
    · intro i hi
      obtain ⟨hs, hw⟩ := mem_filter.mp hi
      simpa [splice, hw] using h i hs
  · rintro ⟨hu, hv⟩ i hi
    cases h : w i with
    | true => simpa [splice, h] using hu i (mem_filter.mpr ⟨hi,h⟩)
    | false => simpa [splice, h] using hv i (mem_filter.mpr ⟨hi,h⟩)

theorem cylinder_rejoin (p : (I → C) → ℝ) (w : I → Bool) (x : I → C) (s : Finset I) :
    cylinder (rejoin p w) x s =
      cylinder p x (s.filter (fun i => w i = true)) *
      cylinder p x (s.filter (fun i => w i = false)) := by
  have h := rejoin_expect p w (fun y => if ∀ i ∈ s, y i = x i then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold cylinder
  rw [h, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [(splice_match w s x u v).trans and_comm, ite_mul, mul_ite, mul_zero, zero_mul, ite_and]

theorem rejoin_eq (p : (I → C) → ℝ) (w : I → Bool) (x : I → C) :
    rejoin p w x =
      cylinder p x (univ.filter (fun i => w i = true)) *
      cylinder p x (univ.filter (fun i => w i = false)) := by
  rw [← cylinder_univ (rejoin p w) x, cylinder_rejoin]

theorem cylinder_ge {p : (I → C) → ℝ} (h : ∀ x, 0 ≤ p x) (x : I → C) (s : Finset I) :
    p x ≤ cylinder p x s := by
  unfold cylinder
  have one := Finset.single_le_sum
    (f := fun y : I → C => if ∀ i ∈ s, y i = x i then p y else 0)
    (fun y _ => ite_nonneg (h y) le_rfl) (mem_univ x)
  rw [ite_eq_left (show (∀ i ∈ s, x i = x i) by simp)] at one
  exact one

/-- Entropy of the projected row law, averaging over the original rows. -/
def projectedEntropy (p : (I → C) → ℝ) (s : Finset I) : ℝ :=
  -∑ x, p x * Real.log (cylinder p x s)

/-- Loss of joint entropy compared with independent letter blocks. -/
def deficit (p : (I → C) → ℝ) (w : I → Bool) : ℝ :=
  projectedEntropy p (univ.filter (fun i => w i = true)) +
    projectedEntropy p (univ.filter (fun i => w i = false)) - projectedEntropy p univ

private def gap (a b : ℝ) : ℝ := a * (Real.log a - Real.log b) + (b - a)

private theorem gap_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (support : 0 < a → 0 < b) (hne : a ≠ b) : 0 < gap a b := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa [gap] using (lt_of_le_of_ne hb hne)
  have hpos := support h
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos h)
    (mt (div_eq_one_iff_eq h.ne').mp hne.symm)
  have ht := mul_lt_mul_of_pos_left hlog h
  rw [Real.log_div hpos.ne' h.ne', mul_sub a (b / a), mul_div_cancel₀ b h.ne', mul_one] at ht
  unfold gap
  linarith

variable {p : (I → C) → ℝ}

private theorem rejoin_nonneg (h : ∀ x, 0 ≤ p x) (w : I → Bool) (x : I → C) :
    0 ≤ rejoin p w x := by
  rw [rejoin_eq]
  exact mul_nonneg ((h x).trans (cylinder_ge h x _)) ((h x).trans (cylinder_ge h x _))

private theorem rejoin_pos (h : ∀ x, 0 ≤ p x) (w : I → Bool) (x : I → C) (hx : 0 < p x) :
    0 < rejoin p w x := by
  rw [rejoin_eq]
  exact mul_pos (hx.trans_le (cylinder_ge h x _)) (hx.trans_le (cylinder_ge h x _))

private theorem rejoin_gap_nonneg (h : ∀ x, 0 ≤ p x) (w : I → Bool) (x : I → C) :
    0 ≤ gap (p x) (rejoin p w x) := by
  by_cases hx : p x = rejoin p w x
  · simp only [hx, gap, sub_self, mul_zero, add_zero, le_refl]
  exact (gap_strict (h x) (rejoin_nonneg h w x) (rejoin_pos h w x) hx).le

private theorem deficit_eq (hp : totalMass p = 1) (h : ∀ x, 0 ≤ p x) (w : I → Bool) :
    deficit p w = ∑ x, gap (p x) (rejoin p w x) := by
  have hr := total_rejoin hp w
  unfold totalMass at hr hp
  simp only [gap, sum_add_distrib, sum_sub_distrib, hp, hr, sub_self, add_zero]
  unfold deficit projectedEntropy
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    sub_neg_eq_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [cylinder_univ, rejoin_eq]
  rcases (h x).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [Real.log_mul (hx.trans_le (cylinder_ge h x _)).ne'
      (hx.trans_le (cylinder_ge h x _)).ne']
    ring

theorem deficit_nonneg (hp : totalMass p = 1) (h : ∀ x, 0 ≤ p x) (w : I → Bool) :
    0 ≤ deficit p w := by
  rw [deficit_eq hp h]
  exact Finset.sum_nonneg fun x _ => rejoin_gap_nonneg h w x

/-- Zero entropy deficit forces actual independence of every pair of subpatterns. -/
theorem factors_of_zero {w : I → Bool}
    (hp : totalMass p = 1) (h : ∀ x, 0 ≤ p x) (hz : deficit p w = 0) : Factors p w := by
  rw [deficit_eq hp h] at hz
  have he : p = rejoin p w := by
    funext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => rejoin_gap_nonneg h w y)).mp hz x (mem_univ _)
    by_contra hne
    exact (gap_strict (h x) (rejoin_nonneg h w x) (rejoin_pos h w x) hne).ne hx.symm
  intro x s
  exact (congrArg (fun q => cylinder q x s) he).trans (cylinder_rejoin p w x s)

/-- One representative per pattern, with the unspecified coordinates filled from a. -/
def Represents (a x : I → C) (s : Finset I) : Prop := ∀ i ∉ s, x i = a i

omit [Fintype I] [Fintype C] in
private theorem represents_iff (a x y : I → C) (s : Finset I) :
    (Represents a y s ∧ ∀ i ∈ s, x i = y i) ↔ (fun i => if i ∈ s then x i else a i) = y := by
  constructor
  · rintro ⟨hr,hx⟩
    funext i
    by_cases hi : i ∈ s
    · exact (ite_eq_left hi).trans (hx i hi)
    · exact (ite_eq_right hi).trans (hr i hi).symm
  · rintro rfl
    exact ⟨fun _ hi => ite_eq_right hi, fun _ hi => (ite_eq_left hi).symm⟩

theorem projectedEntropy_eq (p : (I → C) → ℝ) (s : Finset I) (a : I → C) :
    projectedEntropy p s =
      -∑ y, if Represents a y s then cylinder p y s * Real.log (cylinder p y s) else 0 := by
  unfold projectedEntropy
  congr 1
  have expand (y : I → C) :
      (if Represents a y s then cylinder p y s * Real.log (cylinder p y s) else 0) =
        ∑ x, if (fun i => if i ∈ s then x i else a i) = y
          then p x * Real.log (cylinder p x s) else 0 := by
    conv_lhs => arg 2; lhs; unfold cylinder
    by_cases hy : Represents a y s
    case neg => simp [← represents_iff, hy]
    rw [ite_eq_left hy, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp only [ite_mul, zero_mul, ← represents_iff, and_iff_right hy]
    split
    · next h =>
        have e : cylinder p y s = cylinder p x s := by
          unfold cylinder
          apply Finset.sum_congr rfl
          intro u _
          exact if_congr (forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]) rfl rfl
        rw [e]
    · rfl
  simp only [expand]
  rw [Finset.sum_comm]
  simp

omit [Fintype I] [Fintype C] in
private theorem represents_map (a x : I → C) (s : Finset I) (step : Equiv.Perm I) :
    Represents (a ∘ step.symm) (x ∘ step.symm) (s.map step.toEmbedding) ↔ Represents a x s := by
  unfold Represents
  rw [← step.forall_congr_right]
  simp

theorem projectedEntropy_map (a : I → C) (s : Finset I) (step : Equiv.Perm I)
    (hm : ∀ x, cylinder p x s = cylinder p (x ∘ step.symm) (s.map step.toEmbedding)) :
    projectedEntropy p s = projectedEntropy p (s.map step.toEmbedding) := by
  rw [projectedEntropy_eq p s a, projectedEntropy_eq p _ (a ∘ step.symm)]
  congr 1
  let e : (I → C) ≃ (I → C) := {
    toFun := fun x => x ∘ step.symm
    invFun := fun x => x ∘ step
    left_inv := fun x => by ext; simp
    right_inv := fun x => by ext; simp }
  apply Fintype.sum_equiv e
  intro x
  simp only [e, Equiv.coe_fn_mk, represents_map, hm x]

theorem matching_deficit {w : I → Bool} {step : Equiv.Perm I}
    (hm : Matches p w step) (a : I → C) :
    deficit p w = deficit p (w ∘ step.symm) := by
  have he (b : Bool) := projectedEntropy_map a _ step (fun x => hm x univ b)
  unfold deficit
  rw [he true, he false]
  simp only [Finset.map_filter, Finset.map_univ_equiv, Function.comp_def]

/-- Only the shifted partition needs a zero-deficit estimate. -/
theorem nonpower_product_of_entropy {n : ℕ} [NeZero n] {word : Fin n → Bool} (hw : NonPower word)
    {mass : (Fin n → C) → ℝ} (ht : totalMass mass = 1) (h : ∀ y, 0 ≤ mass y)
    (hz : deficit mass (word ∘ (finRotate n).symm) = 0)
    (hm : Matches mass word (finRotate n)) (x : Fin n → C) :
    mass x = ∏ i : Fin n, cylinder mass (fun _ => x i) {0} :=
  nonpower_product hw ht (factors_of_zero ht h ((matching_deficit hm x).trans hz))
    (factors_of_zero ht h hz) hm x

end
end FerayNonpower
