import Conjectures.UlamLowSupply

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

variable (g : Good k n m)
include g

theorem x_product (i j : Fin k) :
    (∏ t ∈ univ.erase j, xCost n m i t) ≤
      (800*(n:ℝ)^b k/n)^(k-1)*(p n m)⁻¹ := by
  have pn := g.pn
  simp only [xCost,prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ j),
    card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [prod_ite_eq']
  split
  · exact le_rfl
  exact (one_le_inv₀ g.pp).mpr g.cap

theorem pair_product (i j : Fin k) :
    (∏ t ∈ univ.erase j, pairCost n m i t) ≤ (200*(n:ℝ)/m)^(k-1)*(n:ℝ)^(-a k) := by
  have pn := g.pn
  have pm := g.pm
  simp only [pairCost,prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ j),
    card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let T := (univ.erase j).erase i
  have num : 1 ≤ T.card := by
    have l := g.hk
    have b : (univ.erase j).card ≤ T.card+1 := by
      by_cases x : i ∈ univ.erase j
      · unfold T
        rw [card_erase_of_mem x]
        omega
      unfold T
      rw [erase_eq_of_notMem x]
      omega
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
    omega
  have eq : ((univ.erase j).filter (fun t => t ≠ i)) = T := by
    ext t
    simp [T,and_comm]
  have repr (t : Fin k) : (if t = i then 1 else (n:ℝ)^(-a k)) =
      (if t ≠ i then (n:ℝ)^(-a k) else 1) := by by_cases h : t = i <;> simp [h]
  simp_rw [repr]
  rw [← prod_filter,eq,prod_const]
  exact (pow_le_pow_of_le_one (by positivity : 0 ≤ (n:ℝ)^(-a k)) g.na num).trans_eq (pow_one _)

end
end Ulam.Low
