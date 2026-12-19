import Conjectures.JointWordSpareSlot

/-! Linearity and domination for absolutely summable expectations.
These apply both to a single slot and to a tuple of slots. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

variable {P : Type} {v : P → ℝ} {A B : P → ℝ} {D L : ℝ}

theorem weight_const (hv : GoodMass v) (d : ℝ) : weightMean v (fun _ => d) = d := by
  rw [weightMean,tsum_mul_right,hv.2.tsum_eq,one_mul]

theorem weight_linear (hv : GoodMass v) (ha : ∀ i, |A i| ≤ M) (hb : ∀ i, |B i| ≤ L)
    (a b : ℝ) :
    (weightMean v fun i => a * A i + b * B i) = a * weightMean v A + b * weightMean v B := by
  apply HasSum.tsum_eq
  refine (((weight_sum hv ha).mul_left a).add ((weight_sum hv hb).mul_left b)).congr_fun ?_
  intro i
  ring

theorem weight_abs_le (hv : GoodMass v) (ha : ∀ i, |A i| ≤ M) (hb : ∀ i, |B i| ≤ L)
    (he : ∀ i, |A i| ≤ B i + D) : |weightMean v A| ≤ weightMean v B + D := by
  have ht := ((weight_sum hv hb).add (hv.2.mul_right D))
  rw [one_mul] at ht
  have hs := (weight_sum hv ha).summable.norm
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans (hasSum_le ?_ hs.hasSum ht)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hv.1 i),← mul_add]
  exact mul_le_mul_of_nonneg_left (he i) (hv.1 _)

theorem weight_total (hv : GoodMass v) {F : Fin n → P → ℝ}
    (h : ∀ j i, |F j i| ≤ M) :
    (weightMean v fun i => ∑ j, F j i) = ∑ j, weightMean v (F j) := by
  apply HasSum.tsum_eq
  refine (hasSum_sum (s := univ) (fun j _ => weight_sum hv (h j))).congr_fun ?_
  intro i
  rw [mul_sum]

theorem ticket_abs (q : Prop) : |ticket q| ≤ 1 := by
  rw [abs_of_nonneg (ticket_range q).1]
  exact (ticket_range q).2

end
end FerayNonpower.Joint
