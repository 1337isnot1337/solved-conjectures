import StarLocal

/-!
# A local count for singleton links

This is the distinct-vertex part of a link version of Chao and Dong,
arXiv:2201.05181, Lemma 2. Work on one (r+1)-set X. Each edge of E
makes every two of its vertices neighbors. No uniformity assumption on
the other edges is needed.
-/

namespace Stars
open Finset

/-- Count v whose deletion leaves an edge meeting the closed neighborhood
of v. At least as many vertices have closed neighborhoods covering X. -/
theorem pointwise {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {r : ℕ}
    (hr : 3 ≤ r) (X : Finset A) (size : X.card = r+1) :
    (X.filter fun v => X.erase v ∈ E ∧ ¬ Disjoint (X.erase v) (linkBlock E {v})).card ≤
      (X.filter fun v => X ⊆ linkBlock E {v}).card := by
  let P := X.filter fun v => X.erase v ∈ E ∧ ¬ Disjoint (X.erase v) (linkBlock E {v})
  let C := X.filter fun v => X ⊆ linkBlock E {v}
  change P.card ≤ C.card
  have sub : P ⊆ X := filter_subset _ _
  -- Two choices of omitted vertex other than u suffice. For each x choose
  -- one of them different from x, so that the edge contains both u and x.
  have covers (u) (hu : u ∈ X) (two : 2 ≤ (P.erase u).card) : u ∈ C := by
    refine mem_filter.mpr ⟨hu, ?_⟩
    intro x hx
    obtain ⟨v, hv, out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset A).card < (P.erase u).card by rw [card_singleton]; omega)
    obtain ⟨vu, vp⟩ := mem_erase.mp hv
    have edge := (mem_filter.mp vp).2.1
    have inside : {u} ⊆ X.erase v := singleton_subset_iff.mpr (mem_erase.mpr ⟨vu.symm, hu⟩)
    exact subset_linkBlock_of_edge edge inside
      (mem_erase.mpr ⟨fun eq => out (mem_singleton.mpr eq.symm), hx⟩)
  by_cases many : 3 ≤ P.card
  · apply card_le_card
    intro u hu
    exact covers u (sub hu) (by have := card_erase_add_one hu; omega)
  by_cases two : P.card = 2
  · have rest : X \ P ⊆ C := by
      intro u hu
      obtain ⟨ux, out⟩ := mem_sdiff.mp hu
      exact covers u ux (by rw [erase_eq_of_notMem out, two])
    exact le_trans (by have := card_sdiff_add_card_eq_card sub; omega) (card_le_card rest)
  rcases P.eq_empty_or_nonempty with empty | ⟨v, hv⟩
  · simp [empty]
  -- For a single choice of v, any neighbor inside the remaining edge works.
  obtain ⟨_, edge, meets⟩ := mem_filter.mp hv
  obtain ⟨u, hu, near⟩ := not_disjoint_iff.mp meets
  obtain ⟨ne, ux⟩ := mem_erase.mp hu
  have back : v ∈ linkBlock E {u} := by
    have h := (mem_union.mp near).resolve_left (mt mem_singleton.mp ne)
    obtain ⟨F, hf, uf⟩ := mem_biUnion.mp h
    obtain ⟨fe, vf⟩ := mem_filter.mp hf
    exact subset_linkBlock_of_edge fe (singleton_subset_iff.mpr uf) (singleton_subset_iff.mp vf)
  have member : u ∈ C := by
    refine mem_filter.mpr ⟨ux, ?_⟩
    intro x hx
    by_cases eq : x = v
    · exact eq.symm ▸ back
    exact subset_linkBlock_of_edge edge (singleton_subset_iff.mpr hu) (mem_erase.mpr ⟨eq, hx⟩)
  have pos : 0 < C.card := card_pos.mpr ⟨u, member⟩
  omega

end Stars
