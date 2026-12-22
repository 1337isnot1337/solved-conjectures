import Conjectures.MooreLimitSquare
import Conjectures.MooreRootsDefs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The root counts of a polynomial are the sum of the corresponding
counts for its irreducible factors, including all multiplicities. -/

namespace MooreGap.Limit
open Finset Roots
open scoped Classical
noncomputable section

variable {k : ℕ}
abbrev Linear (k : ℕ) := (Fin k → ℝ) →ₗ[ℝ] ℝ
def counts (b : ℝ → Fin k) (R : Multiset ℝ) (i : Fin k) : ℝ :=
  ((R.filter fun x => b x = i).card : ℝ)

theorem counts_add (b : ℝ → Fin k) (R T : Multiset ℝ) :
    counts b (R+T) = counts b R + counts b T := by
  ext i
  simp [counts]

theorem counts_val (b : ℝ → Fin k) (S : Finset ℝ) :
    counts b S.val = count S b := by
  ext i
  rfl

theorem charge (L : Linear k) (b : ℝ → Fin k) (δ : ℝ) (T : Multiset (Finset ℝ))
    (each : ∀ S ∈ T, |L (count S b)| ≤ S.card * δ) :
    |L (counts b (T.map Finset.val).sum)| ≤ (T.map Finset.val).sum.card * δ := by
  induction T using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.sum_zero,show counts b 0 = 0 by ext; simp [counts]]
    simp
  | cons S T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,counts_add,counts_val,map_add,
      Multiset.card_add,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (each S (Multiset.mem_cons_self _ _))
      (ih fun s h => each s (Multiset.mem_cons_of_mem h)))

theorem witness (L : Linear k) (b : ℝ → Fin k) (δ : ℝ) (pos : 0 < δ)
    (T : Multiset (Finset ℝ)) (R : Multiset ℝ) (eq : R = (T.map Finset.val).sum)
    (big : δ < |L (proportion R b)|) :
    ∃ S ∈ T, S.card * δ < |L (count S b)| := by
  by_contra! bad
  have h := charge L b δ T bad
  rw [← eq] at h
  have prop : proportion R b = ((R.card:ℝ)⁻¹) • counts b R := by
    ext i
    simp only [proportion,counts,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [prop,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (R.card:ℝ)⁻¹)] at big
  have up := mul_le_mul_of_nonneg_left h (show 0 ≤ (R.card:ℝ)⁻¹ by positivity)
  by_cases empty : R.card = 0
  · rw [empty,Nat.cast_zero,inv_zero,zero_mul] at big
    exact (not_lt.mpr pos.le) big
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr empty)] at up
  exact big.not_ge up

end
end MooreGap.Limit
