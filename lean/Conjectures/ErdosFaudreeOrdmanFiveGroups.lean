import Conjectures.ErdosFaudreeOrdmanFiveReduction

/-! The three kinds of neighbor cliques and their inclusion prices.
A selection indexed by none is independent of a distinguished label. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift
open scoped Classical
noncomputable section

abbrev Label := Option (Fin 5)

def groupLabels (i : Face) := if i.card = 2 then i else univ \ i

def used (i j : Face) :=
  if i.card = 2 ∧ j.card = 4 then groupLabels i else groupLabels i ∩ j

def belongs (i j : Face) : Label → Prop
  | none => i.card = 4 ∨ (i.card = 2 ∧ 3 ≤ j.card)
  | some c => c ∈ used i j

def cluster (i : Face) (c : Label) := univ.filter fun j => edge i j ∧ belongs i j c

def portion (i : Face) : Label → ℝ
  | none => if i.card = 2 then 2/10 else if i.card = 4 then 1 else 0
  | some c => if c ∈ groupLabels i then
      (if i.card = 2 then 4/10 else if i.card = 3 then 5/10 else 0) else 0

variable {i j k : Face} {c : Label}

theorem portion_nn (i : Face) (c : Label) : 0 ≤ portion i c := by
  cases c <;> simp only [portion] <;> split_ifs <;> norm_num

private theorem used_sub (i j : Face) : used i j ⊆ groupLabels i := by
  unfold used
  split
  · exact Subset.rfl
  exact inter_subset_left

theorem portion_sum (i : Face) : ∑ c, portion i c ≤ 1 := by
  rw [Fintype.sum_option]
  simp only [portion,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  by_cases h : i.card = 2
  · norm_num [groupLabels,h]
  have eq : (groupLabels i).card = 5-i.card := by
    simp [groupLabels,h,card_sdiff_of_subset (subset_univ _)]
  rw [eq]
  by_cases e : i.card = 3
  · norm_num [e]
  simp [h,e]
  split <;> norm_num

theorem edge_sizes (he : edge i j) :
    (i ∩ j).card = 1 ∧ ((i.card = 2 ∧ 2 ≤ j.card ∧ j.card ≤ 4) ∨
      (i.card = 3 ∧ (j.card = 2 ∨ j.card = 3)) ∨ (i.card = 4 ∧ j.card = 2)) := by
  unfold edge kept at he
  omega

theorem mem_cluster : j ∈ cluster i c ↔ edge i j ∧ belongs i j c :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem inclusion (he : edge i j) :
    ∑ c, (if j ∈ cluster i c then portion i c else 0) = priceAt i j := by
  have eq (k : Fin 5) : (if j ∈ cluster i (some k) then portion i (some k) else 0) =
      if k ∈ used i j then (if i.card = 2 then (4:ℝ)/10 else if i.card = 3 then 5/10 else 0)
      else 0 := by
    simp only [mem_cluster,he,true_and,belongs,portion]
    split
    · next hk => rw [ite_eq_left (used_sub i j hk)]
    rfl
  rw [Fintype.sum_option]
  simp only [eq,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  simp only [mem_cluster,he,true_and,belongs,portion,priceAt]
  obtain ⟨hd,hr⟩ := edge_sizes he
  rcases hr with ⟨a,b,d⟩|⟨a,b⟩|⟨a,b⟩
  · have h : j.card = 2 ∨ j.card = 3 ∨ j.card = 4 := by omega
    rcases h with e|e|e <;> norm_num [used,groupLabels,a,e,price,hd]
  · have hs : (used i j).card + (i ∩ j).card = j.card := by
      have eq' : used i j = j \ i := by
        ext
        simp [used,groupLabels,a]
        tauto
      rw [eq',inter_comm]
      exact card_sdiff_add_card_inter j i
    rcases b with e|e
    · have q : (used i j).card = 1 := by omega
      norm_num [a,e,price,q]
    have q : (used i j).card = 2 := by omega
    norm_num [a,e,price,q]
  norm_num [a,b,price]

private theorem overlap_of_card (h : 5 < j.card + k.card) : meet (masks 5) j k := by
  have hu : (j ∪ k).card ≤ 5 := by simpa using card_le_univ (j ∪ k)
  have e := card_inter_add_card_union j k
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (j ∩ k).card by omega)
  exact ⟨u,by simp [masks,(mem_inter.mp hu).1],by simp [masks,(mem_inter.mp hu).2]⟩

theorem cluster_clique (hj : j ∈ cluster i c) (hk : k ∈ cluster i c) :
    meet (masks 5) j k := by
  obtain ⟨ej,bj⟩ := (mem_filter.mp hj).2
  obtain ⟨ek,bk⟩ := (mem_filter.mp hk).2
  obtain ⟨dj,sj⟩ := edge_sizes ej
  obtain ⟨dk,sk⟩ := edge_sizes ek
  cases c with
  | none =>
    simp only [belongs] at bj bk
    rcases bj with hi|hi
    · have l : (j \ i).Nonempty := by
        have e := card_sdiff_add_card_inter j i
        rw [inter_comm] at e
        exact card_pos.mp (by omega)
      have r : (k \ i).Nonempty := by
        have e := card_sdiff_add_card_inter k i
        rw [inter_comm] at e
        exact card_pos.mp (by omega)
      have one : (univ \ i).card = 1 := by simp [card_sdiff_of_subset (subset_univ _),hi]
      obtain ⟨a,ha⟩ := card_eq_one.mp one
      have inc {m : Face} (e : (m \ i).Nonempty) : a ∈ m := by
        obtain ⟨u,hu⟩ := e
        obtain ⟨l,r⟩ := mem_sdiff.mp hu
        have eq : u ∈ univ \ i := mem_sdiff.mpr ⟨mem_univ _,r⟩
        rw [ha,mem_singleton] at eq
        exact eq ▸ l
      exact ⟨a,by simp [masks,inc l],by simp [masks,inc r]⟩
    exact overlap_of_card (by omega)
  | some a =>
    simp only [belongs,used] at bj bk
    split at bj
    · exact overlap_of_card (by omega)
    split at bk
    · exact overlap_of_card (by omega)
    exact ⟨a,by simp [masks,(mem_inter.mp bj).2],by simp [masks,(mem_inter.mp bk).2]⟩

end
end ErdosFaudreeOrdmanRectangle.Five
