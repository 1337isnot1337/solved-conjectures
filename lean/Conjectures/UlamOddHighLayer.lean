import Conjectures.UlamOddHighBasis

/-! A first missing size forces disjoint sets of extra positions, one set per subset of that size. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {d : ℕ} {X : Finset ℕ}
  {cl : Finset P → Finset P} {S T I J : Finset P} {x y : P}

theorem Basis.layer (h : Basis d X cl S) (size : Fintype.card P = 2*d+1)
    {j b : ℕ} (small : j < d) (prior : range j ⊆ X)
    (skip : ∀ k ∈ X, j ≤ k → j+b ≤ k) : d.choose j * b ≤ d+1 := by
  let extra (I : Finset P) := flat cl S I \ I
  let L := powersetCard j S
  have dis : (↑L : Set (Finset P)).PairwiseDisjoint extra := by
    intro I hi J hj ne
    obtain ⟨i,ai⟩ := mem_powersetCard.mp hi
    obtain ⟨k,ak⟩ := mem_powersetCard.mp hj
    have lt : (I ∩ J).card < j := by
      by_contra! low
      have e := eq_of_subset_of_card_le (inter_subset_left (s₁:=I) (s₂:=J)) (ai.trans_le low)
      exact ne (eq_of_subset_of_card_le (e ▸ (inter_subset_right (s₁:=I) (s₂:=J))) (ak.trans_le ai.ge))
    have eq := h.flat_eq (inter_subset_left.trans i : I ∩ J ⊆ S)
      ((range_mono lt).trans prior)
    refine disjoint_left.mpr fun x hx hy => ?_
    have a := flat_inter (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)
    rw [eq] at a
    exact (mem_sdiff.mp hx).2 (mem_inter.mp a).1
  have bound (I : Finset P) (hi : I ∈ L) : b ≤ (extra I).card := by
    obtain ⟨i,ai⟩ := mem_powersetCard.mp hi
    have st : I ⊂ S := ⟨i,fun bad => by
      have m := card_le_card bad
      rw [h.card,ai] at m
      omega⟩
    have lim := skip _ (h.flat_size st) (ai.symm.trans_le (card_le_card (h.in_flat i)))
    unfold extra
    rw [card_sdiff_of_subset (h.in_flat i)]
    omega
  have out : L.biUnion extra ⊆ univ \ S := by
    intro x hx
    obtain ⟨I,_,e⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hxS => (mem_sdiff.mp e).2
      ((h.at_position hxS).mp (mem_sdiff.mp e).1)⟩
  have total := sum_le_sum bound
  rw [← card_biUnion dis,sum_const,smul_eq_mul] at total
  have full := total.trans (card_le_card out)
  rw [show L = powersetCard j S from rfl,card_powersetCard,h.card,
    card_sdiff_of_subset (subset_univ S),card_univ,size,h.card] at full
  omega

end
end Ulam.Odd.High
