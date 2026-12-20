import Conjectures.ErdosFaudreeOrdmanSixDesign

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
open Finset Lift Packing
noncomputable section

abbrev Mask := Finset (Fin 6)

def v (i : Mask) (c : Fin 6) := if c ∈ i then (weight i.card : ℝ)/10000 else 0
def θ (i : Mask) (c : Fin 6) :=
  if c ∈ i then (inner i.card : ℝ)/10000 else (outer i.card : ℝ)/10000
def H (i : Mask) := (room i.card : ℝ)/100000000
def G (i j : Mask) := (prod i.card j.card (i ∩ j).card : ℝ)/100000000
def B (i j : Mask) := (den i.card j.card (i ∩ j).card : ℝ)/100000000
def L (i j : Mask) := (price i.card j.card (i ∩ j).card : ℝ)/10000
def R (i j : Mask) := (slope i.card j.card : ℝ)/10000

theorem size (i : Mask) : i.card ≤ 6 := (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem codes {i j : Mask} (ne : i ≠ j) (hm : meet (masks 6) i j) :
    pair i.card j.card (i ∩ j).card := by
  apply pair_test _ _ _ (size _) (size _)
  · obtain ⟨x,hx,hy⟩ := hm
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩⟩
  · exact card_le_card inter_subset_left
  · exact card_le_card inter_subset_right
  · rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (size _) _
  · by_contra! he
    exact ne ((eq_of_subset_of_card_le inter_subset_left he.1.ge).symm.trans
      (eq_of_subset_of_card_le inter_subset_right he.2.ge))

theorem nn (i : Mask) (c : Fin 6) : 0 ≤ v i c := by unfold v; split <;> positivity

theorem clique (i j : Mask) (c : Fin 6) (hi : 0 < v i c) (hj : 0 < v j c) :
    meet (masks 6) i j := by
  refine ⟨c,mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · by_contra n; simp [v,n] at hi
  · by_contra n; simp [v,n] at hj

theorem gram_eq (i j : Mask) : gram v i j = G i j := by
  have eq (x : Fin 6) : v i x * v j x = if x ∈ i ∩ j then
      (weight i.card : ℝ) * weight j.card / 100000000 else 0 := by
    simp only [v, mem_inter]
    split_ifs <;> first | ring1 | tauto
  simp only [gram,eq,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,G,prod,Nat.cast_mul]
  ring

theorem pos (i : Mask) : 0 < H i := by
  have h : 0 < room i.card := Nat.sub_pos_of_lt (row_test _ (size i)).2
  unfold H
  positivity

theorem diag (i : Mask) : gram v i i + H i ≤ 1 := by
  rw [gram_eq,G,inter_self,H,room,Nat.cast_sub (row_test _ (size i)).2.le]
  push_cast
  linarith

theorem prob (i : Mask) (c : Fin 6) : 0 ≤ θ i c := by unfold θ; split <;> positivity

theorem prices (i j : Mask) : (∑ c ∈ j, θ i c) = L i j := by
  have eq (c : Fin 6) : θ i c =
      (if c ∈ i then (inner i.card : ℝ)/10000 else 0) +
      (if c ∈ i then 0 else (outer i.card : ℝ)/10000) := by by_cases h : c ∈ i <;> simp [θ,h]
  have he : (j \ i).card = j.card - (i ∩ j).card := by
    rw [inter_comm]
    have := card_sdiff_add_card_inter j i
    omega
  have out : (∑ c ∈ j, if c ∈ i then (0:ℝ) else (outer i.card : ℝ)/10000) =
      ∑ _c ∈ j \ i, (outer i.card : ℝ)/10000 := by
    rw [show j \ i = j.filter (fun c => c ∉ i) by ext; simp, sum_filter]
    simp
  simp only [eq,sum_add_distrib,out,sum_ite_mem,sum_const,nsmul_eq_mul,he,inter_comm j i,L,
    price,Nat.cast_add,Nat.cast_mul]
  ring

theorem total (i : Mask) : ∑ c, θ i c ≤ 1 := by
  have ha : (price i.card 6 i.card : ℝ) ≤ 10000 := by exact_mod_cast (row_test _ (size i)).1
  rw [prices,L,inter_univ,card_univ,Fintype.card_fin]
  linarith

theorem cover (i j : Mask) :
    L i j ≤ ∑ c, if j ∈ masks 6 c then θ i c else 0 := by
  simp only [masks,mem_filter,mem_univ,true_and,sum_ite_mem,univ_inter,prices,le_refl]

theorem symm (i j : Mask) : G i j = G j i := by
  rw [G,G,inter_comm,prod,prod,mul_right_comm]

theorem den_symm (i j : Mask) : B i j = B j i := by
  rw [B,B,inter_comm,den,den,min_comm,max_comm]

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
