import Conjectures.PCFHighSplit

/-! The degree charge in the auxiliary graph and the neighborhood
requirements supplied by its forced cliques. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] {N : V → Finset V} {X : Finset V} {h L : ℕ}

theorem aux_budget [Fintype V] (sn : Simple N) (hp : 1 ≤ h)
    (X : Finset V) (L : ℕ) (x : V) :
    (aux N X h x).card + h * (incidence ((middle N X h L).image (front N X)) x).card ≤
      h*(N x).card := by
  let M := middle N X h L
  have use := local_incidence sn (S := front N X) (fun _ => inter_subset_left) M x
  have c : (aux N X h x).card ≤ h*((N x) \ M).card := by
    by_cases hx : x ∈ X
    · rw [aux,ite_eq_left hx]
      have sub : (N x).biUnion (targets N X h x) ⊆
          ((N x) \ M).biUnion (targets N X h x) := by
        intro y hy
        obtain ⟨v,hv,ht⟩ := mem_biUnion.mp hy
        refine mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,ht⟩
        intro hm
        obtain ⟨low,n,_⟩ := (mem_filter.mp hm).2
        have no : ¬(front N X v).card ≤ h+1 := by omega
        simp [targets,low,no] at ht
      refine (card_le_card sub).trans (union_bound _ _ ?_)
      intro v hv
      have mem : x ∈ front N X v := mem_inter.mpr ⟨sn.symm (mem_sdiff.mp hv).1,hx⟩
      rw [targets]
      split
      · simpa using hp
      split
      · rw [card_erase_of_mem mem]
        omega
      · simp
    simp [aux,hx]
  calc
    _ ≤ h*((N x) \ M).card + h*((N x) ∩ M).card :=
      Nat.add_le_add c (Nat.mul_le_mul_left _ ((card_le_card use).trans card_image_le))
    _ = _ := by rw [← mul_add,card_sdiff_add_card_inter]

theorem clique_witnesses [DecidableEq C] {v : V} {c : V → C} {A : V → Finset C}
    (sn : Simple N) (low : v ∉ X) (tiny : (front N X v).card ≤ h+1)
    (ok : Coloring (aux N X h) A c) :
    (front N X v).card ≤ (witnesses c (front N X v)).card := by
  apply card_le_card
  intro i hi
  rw [mem_witnesses]
  exact ⟨hi,fun j hj eq => by
    by_contra ne
    exact ok.2 i j (aux_clique sn low tiny hi hj ne) eq.symm⟩

end PCF
