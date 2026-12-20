import Conjectures.MubayiCross

/-! Summing the cross-block part of the apex link. -/

namespace LiuMubayiNonjump.Canopy

open scoped Classical
open Finset
noncomputable section

variable {I : Type} [Fintype I]

private theorem oriented_pairs (x : I → ℝ) :
    2 * (∑ i, ∑ j, if Fintype.equivFin I i < Fintype.equivFin I j then x i*x j else 0)
      = (∑ i, x i)^2 - ∑ i, (x i)^2 := by
  let n := Fintype.equivFin I
  let f : I → I → ℝ := fun i j => if n i < n j then x i*x j else 0
  have eq (i j : I) : x i*x j = f i j + f j i + (if i=j then x i^2 else 0) := by
    rcases lt_trichotomy (n i) (n j) with h|h|h
    · have ne : i ≠ j := fun e => h.ne (congrArg n e)
      simp [f, h, ne, h.asymm]
    · obtain rfl := n.injective h
      simp [f, sq]
    · have ne : i ≠ j := fun e => h.ne' (congrArg n e)
      simp [f, h, ne, h.asymm, mul_comm]
  have split : (∑ i, x i)^2 = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) + ∑ i, x i^2 := by
    rw [sq, sum_mul_sum]
    simp_rw [eq, sum_add_distrib]
    simp
  rw [← sum_comm (f := f)] at split
  change 2 * (∑ i, ∑ j, f i j) = _
  linarith

variable (B : I → Block)

def totals (w : Peak B → ℝ) (i : I) : ℝ := ∑ a : (B i).V, w (some ⟨i,a⟩)

private theorem cross_sum (w : Peak B → ℝ) :
    (∑ p ∈ crossing B, w (some p.1)*w (some p.2)) =
      ∑ i, ∑ j, if Fintype.equivFin I i < Fintype.equivFin I j then
        totals B w i * totals B w j else 0 := by
  rw [crossing, sum_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp_rw [Fintype.sum_sigma]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : Fintype.equivFin I i < Fintype.equivFin I j
  · simp [h, totals, sum_mul_sum]
  · simp [h]

theorem across_pol (w : Peak B → ℝ) : Pol (across B) w =
    w none * ((∑ i, totals B w i)^2 - ∑ i, (totals B w i)^2)/2 := by
  rw [across, Pol_image_triple (crossing B) (fun _ => none) (fun p => some p.1)
    (fun p => some p.2) w (by simp) (by simp) (fun _ h => corners_ne h)
    (fun _ hp _ hq => crossing_inj hp hq)]
  simp_rw [mul_assoc, ← mul_sum]
  rw [cross_sum B w, ← oriented_pairs (totals B w)]
  ring

end

end LiuMubayiNonjump.Canopy
