import Conjectures.MooreFactorBasic
import Mathlib.Algebra.Polynomial.Splits

namespace MooreGap.Factor
open Finset Polynomial
noncomputable section

variable {p : ℤ[X]} {S : Finset ℝ}

theorem integral_trace (hm : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits)
    (roots : (p.map (Int.castRingHom ℝ)).roots = S.val) :
    ∃ z : ℤ, ∑ x ∈ S, x = (z:ℝ) := by
  have h := sp.nextCoeff_eq_neg_sum_roots_of_monic (hm.map _)
  rw [roots,nextCoeff_map (Int.cast_injective (α := ℝ))] at h
  refine ⟨-p.nextCoeff,?_⟩
  rw [Int.cast_neg]
  change (Int.castRingHom ℝ) p.nextCoeff = -S.val.sum at h
  change _ = -((Int.castRingHom ℝ) p.nextCoeff)
  rw [h,neg_neg]
  change (S.val.map id).sum = _
  rw [Multiset.map_id]

theorem has_root (hm : p.Monic) (hp : p ≠ 1)
    (sp : (p.map (Int.castRingHom ℝ)).Splits)
    (roots : (p.map (Int.castRingHom ℝ)).roots = S.val) : S.Nonempty := by
  apply card_pos.mp
  have eq := sp.natDegree_eq_card_roots
  rw [roots,hm.natDegree_map] at eq
  change 0 < S.val.card
  rw [← eq]
  exact Nat.pos_of_ne_zero (fun z => hp (hm.natDegree_eq_zero.mp z))

end
end MooreGap.Factor
