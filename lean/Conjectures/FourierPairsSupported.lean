import Conjectures.FourierPairsSum

/-! A singleton support fiber survives any cancellation. Every other
occupied fiber costs at least one identification. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq H]

omit [Fintype H] in
theorem push_support_sum (p : G → H) (f : G → ℝ) (y : H) :
    push p f y = ∑ x ∈ (support f).filter (fun x => p x = y), f x := by
  symm
  apply sum_subset
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  intro x hx out
  by_contra ne
  exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,(mem_filter.mp hx).2⟩)

theorem push_subset (p : G → H) (f : G → ℝ) :
    support (push p f) ⊆ (support f).image p := by
  intro y hy
  have ne := (mem_filter.mp hy).2
  rw [push_support_sum] at ne
  obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact mem_image.mpr ⟨x,mem_filter.mp hx⟩

theorem cost (p : G → H) (f : G → ℝ) :
    2*((support f).image p).card ≤ (support f).card + (support (push p f)).card := by
  let T := (support f).image p
  let W := support (push p f)
  have each (y : H) (hy : y ∈ T) :
      2 ≤ ((support f).filter fun x => p x = y).card + if y ∈ W then 1 else 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    let U := (support f).filter fun u => p u = p x
    have xu : x ∈ U := mem_filter.mpr ⟨hx,rfl⟩
    by_cases many : 2 ≤ U.card
    · exact many.trans (Nat.le_add_right _ _)
    have only : U = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr xu)
      (by rw [card_singleton]; omega)).symm
    unfold U at only
    have keep : p x ∈ W := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [push_support_sum,only,sum_singleton]
      exact (mem_filter.mp hx).2
    rw [ite_eq_left keep,only,card_singleton]
  have maps : ∀ x ∈ support f, p x ∈ T := fun _ hx => mem_image_of_mem p hx
  have sum : (∑ y ∈ T, ((support f).filter fun x => p x = y).card) = (support f).card := by
    simpa using sum_fiberwise_of_maps_to maps (fun _ => 1 : G → ℕ)
  have keep : (∑ y ∈ T, if y ∈ W then 1 else 0 : ℕ) = W.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (push_subset p f)]
    simp [W]
  have c := sum_le_sum each
  rw [sum_add_distrib,sum,keep,sum_const,smul_eq_mul,mul_comm] at c
  exact c

end
end FourierDim.Pairs
