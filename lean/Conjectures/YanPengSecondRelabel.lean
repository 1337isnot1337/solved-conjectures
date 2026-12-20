import Conjectures.YanPengSecondDefs

/-! On any q vertices of a host with no q-clique, a relabeling sends
the prescribed edge to a missing edge. -/

namespace YanPengSparsePerfection

open Finset

variable {V : Type} {r q : ℕ}

theorem label_set (X : Finset V) (hX : X.card = q) :
    ∃ f : Fin q ↪ V, univ.map f = X := by
  let σ := (X.equivFinOfCardEq hX).symm
  let f : Fin q ↪ V := ⟨fun i => (σ i).val,Subtype.val_injective.comp σ.injective⟩
  refine ⟨f,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (σ i).property
  simp [hX]

theorem label_missing [DecidableEq V] {G : Finset (Finset V)} (X : Finset V)
    (hX : X.card = q) (free : ¬ Embeds (complete r q) G) {e : Finset (Fin q)}
    (he : e.card = r) : ∃ f : Fin q ↪ V, univ.map f = X ∧ e.map f ∉ G := by
  obtain ⟨f,eq⟩ := label_set X hX
  have miss : ∃ D ∈ complete r q, D.map f ∉ G := by
    by_contra! h
    exact free ⟨f,f.injective,fun D hD => by rw [← map_eq_image]; exact h D hD⟩
  obtain ⟨D,hD,no⟩ := miss
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq e D
    (he.trans (complete_uniform r q _ hD).symm)
  refine ⟨σ.toEmbedding.trans f,?_,?_⟩
  · rw [← map_map,map_univ_equiv,eq]
  rw [← map_map,hσ]
  exact no

theorem deleted_free {e : Finset (Fin q)} (he : e.card = r) :
    ¬ Embeds (complete r q) (deleted r e) := by
  rintro ⟨f,inj,edge⟩
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have mem : e.map σ.symm.toEmbedding ∈ complete r q :=
    mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,he]⟩
  have hit := edge _ mem
  have eq : (e.map σ.symm.toEmbedding).image f = e := by
    change (e.map σ.symm.toEmbedding).image σ = e
    rw [map_eq_image,image_image]
    simp
  rw [eq] at hit
  exact notMem_erase _ _ hit

end YanPengSparsePerfection
