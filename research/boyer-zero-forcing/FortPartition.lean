import MoonMoserSets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A truncated independent-set partition function

The denominator-cleared Moon–Moser bound gives a coefficient inequality
for the derivative of the partition function. At the truncation degree
M, the condition M D ≥ a supplies the last coefficient, where a is
the number of vertices. Comparing logarithmic derivatives then gives
the bound for every nonnegative activity.
-/

namespace Boyer
open Finset

private def part (I : ℕ → ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (M+1), I j * x^j

private def slopeSum (I : ℕ → ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range M, ((j : ℝ) + 1) * I (j+1) * x^j

private theorem part_deriv (I : ℕ → ℝ) (M : ℕ) (x : ℝ) :
    HasDerivAt (part I M) (slopeSum I M x) x := by
  have h : part I M = fun y => (∑ j ∈ range M, I (j+1) * y^(j+1)) + I 0 := by
    funext y
    simp only [part, sum_range_succ', pow_zero, mul_one]
  rw [h]
  apply HasDerivAt.add_const
  unfold slopeSum
  apply HasDerivAt.fun_sum
  intro j _
  have hd := (hasDerivAt_pow (j+1) x).const_mul (I (j+1))
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, ← mul_assoc, mul_comm (I (j+1))] at hd
  exact hd

/-- Coefficientwise comparison, with the last coefficient handled separately. -/
private theorem part_compare (I : ℕ → ℝ) (M : ℕ) (a D x : ℝ)
    (hI : ∀ j, 0 ≤ I j) (hM : a ≤ M * D) (hx : 0 ≤ x)
    (hc : ∀ j : ℕ, a * I j ≤ (j + 1 : ℝ) * I (j+1) + j * D * I j) :
    a * part I M x ≤ (1 + D*x) * slopeSum I M x := by
  have hshift : D*x * slopeSum I M x = ∑ j ∈ range (M+1), (j : ℝ) * D * I j * x^j := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, slopeSum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  rw [add_mul, one_mul, hshift, part, sum_range_succ, sum_range_succ, mul_add, ← add_assoc]
  apply add_le_add
  · rw [mul_sum, slopeSum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (pow_nonneg hx j)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (hI M)) (pow_nonneg hx M)

private theorem part_log_bound (I : ℕ → ℝ) (M : ℕ) (a D w : ℝ)
    (hI : ∀ j, 0 ≤ I j) (hzero : I 0 = 1) (hD : 0 < D) (hM : a ≤ M * D)
    (hw : 0 ≤ w) (hc : ∀ j : ℕ, a * I j ≤ (j + 1 : ℝ) * I (j+1) + j * D * I j) :
    a / D * Real.log (1 + D*w) ≤ Real.log (part I M w) := by
  have pos (x : ℝ) (hx : 0 ≤ x) : 0 < part I M x := by
    rw [part, sum_range_succ', pow_zero, mul_one, hzero]
    exact add_pos_of_nonneg_of_pos
      (sum_nonneg fun j _ => mul_nonneg (hI _) (pow_nonneg hx _)) one_pos
  let L (x : ℝ) := Real.log (part I M x) - a / D * Real.log (1 + D*x)
  let L' (x : ℝ) := slopeSum I M x / part I M x - a / (1 + D*x)
  have derivL (x : ℝ) (hx : 0 ≤ x) : HasDerivAt L (L' x) x := by
    have hd : HasDerivAt (fun y => 1 + D*y) D x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul D).const_add 1
    have hlog := (hd.log (by dsimp; positivity)).const_mul (a / D)
    rw [← mul_div_assoc, div_mul_cancel₀ _ hD.ne'] at hlog
    exact ((part_deriv I M x).log (pos x hx).ne').sub hlog
  have mono : MonotoneOn L (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := L') (convex_Ici 0)
    · exact fun x hx => (derivL x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (derivL x (interior_subset hx)).hasDerivWithinAt
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ (by positivity) (pos x hx'), mul_comm (slopeSum I M x)]
    exact part_compare I M a D x hI hM hx' hc
  have hL0 : L 0 = 0 := by
    simp [L, part, sum_range_succ', hzero]
  have h := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
  rw [hL0] at h
  exact sub_nonneg.mp h

/-- The logarithm of the truncated independent-set partition function is at
least the bound from the average closed neighbourhood size D whenever M D ≥ a. -/
theorem log_partition {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (D : ℝ) (M : ℕ) (w : ℝ) (hD : 0 < D) (ha : 0 < Fintype.card V)
    (he : (Fintype.card V : ℝ) + 2 * (H.edgeFinset.card : ℝ) ≤ Fintype.card V * D)
    (hM : (Fintype.card V : ℝ) ≤ M * D) (hw : 0 ≤ w) :
    (Fintype.card V : ℝ) / D * Real.log (1 + D*w) ≤
      Real.log (∑ j ∈ range (M+1), ((H.indepSetFinset j).card : ℝ) * w^j) := by
  let I (j : ℕ) : ℝ := (H.indepSetFinset j).card
  have hI (j : ℕ) : 0 ≤ I j := Nat.cast_nonneg _
  refine part_log_bound I M (Fintype.card V) D w hI ?_ hD hM hw ?_
  · simp [I, MoonMoserSets.at_zero]
  intro j
  have hratio := MoonMoserSets.ratio H (ℓ := Fintype.card V)
    (q := Fintype.card V + 2 * H.edgeFinset.card) le_rfl j
  have hreal : (Fintype.card V : ℝ) * Fintype.card V * I j ≤
      Fintype.card V * ((j+1 : ℝ) * I (j+1)) +
      j * ((Fintype.card V : ℝ) + 2 * (H.edgeFinset.card : ℝ)) * I j := by
    unfold I
    exact_mod_cast hratio
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha : (0 : ℝ) < Fintype.card V)
  have hcost := mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg j) (hI j))
  linarith only [hreal, hcost]

end Boyer
