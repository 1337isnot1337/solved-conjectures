import Conjectures.CoverProductComplete

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
structure Hub (V U K : Finset α) (r : ℕ) : Prop where
  size : r ≤ U.card
  large : 2 ≤ r
  core : U ⊆ V
  fixed : K ⊆ U
  count : K.card + 1 = r

def spokes (V U K : Finset α) := (V \ U).image (fun x => insert x K)

def construction (V U K : Finset α) (r : ℕ) := U.powersetCard r ∪ spokes V U K

theorem spoke (V U K : Finset α) (r : ℕ) (hx : x ∈ V \ U) :
    insert x K ∈ construction V U K r := by
  exact mem_union_right _ (mem_image_of_mem _ hx)

theorem Hub.spokes_card (g : Hub V U K r) : (spokes V U K).card = (V \ U).card := by
  apply card_image_iff.mpr
  intro x hx y _ h
  have hl : x ∉ K := fun he => (mem_sdiff.mp hx).2 (g.fixed he)
  change insert x K = insert y K at h
  have he : x ∈ insert y K := by rw [← h];exact mem_insert_self _ _
  exact (mem_insert.mp he).resolve_right hl

theorem Hub.system (g : Hub V U K r) : System V (construction V U K r) r := by
  have hc := complete_system (by have := g.large;omega) g.size
  constructor
  · intro e he
    rcases mem_union.mp he with h | h
    · exact (hc.inside h).trans g.core
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact insert_subset (mem_sdiff.mp hx).1 (g.fixed.trans g.core)
  · intro e he
    rcases mem_union.mp he with h | h
    · exact hc.uniform h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [card_insert_of_notMem (fun hk => (mem_sdiff.mp hx).2 (g.fixed hk)),g.count]
  intro x hx
  by_cases h : x ∈ U
  · obtain ⟨e,he,hu⟩ := hc.through h
    exact ⟨e,mem_union_left _ he,hu⟩
  exact ⟨insert x K,spoke V U K r (mem_sdiff.mpr ⟨hx,h⟩),mem_insert_self _ _⟩

theorem Hub.forced (g : Hub V U K r) (hm : M ⊆ construction V U K r)
    (hc : V ⊆ unionOf M) : spokes V U K ⊆ M := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨hv,hu⟩ := mem_sdiff.mp hx
  obtain ⟨f,hf,h⟩ := mem_all.mp (hc hv)
  rcases mem_union.mp (hm hf) with h' | h'
  · exact (hu ((mem_powersetCard.mp h').1 h)).elim
  obtain ⟨y,_,rfl⟩ := mem_image.mp h'
  have he : x = y := (mem_insert.mp h).resolve_right (fun hk => hu (g.fixed hk))
  rwa [he]

theorem Hub.transversal (g : Hub V U K r) (hk : k+r = U.card+1) :
    Transversal V (construction V U K r) k := by
  have hs := g.size
  have hl := g.large
  have hh := g.count
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < K.card)
  obtain ⟨T,ht,hu,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr (g.fixed hx))
    (show ({x} : Finset α).card ≤ k by rw [card_singleton];omega) (by omega : k ≤ U.card)
  refine ⟨⟨T,hu.trans g.core,?_,hc⟩,fun A _ ha => ?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact meet_complete hu (by omega : U.card < T.card+r) h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact ⟨x,mem_insert_of_mem hx,singleton_subset_iff.mp ht⟩
  have hA : Hits (U.powersetCard r) (A ∩ U) := by
    intro e he
    obtain ⟨y,hy,h⟩ := ha (mem_union_left _ he)
    exact ⟨y,hy,mem_inter.mpr ⟨h,(mem_powersetCard.mp he).1 hy⟩⟩
  have h' := dense_hit (complete_dense U r) inter_subset_right hA
  have : (A ∩ U).card ≤ A.card := card_le_card inter_subset_left
  omega

end
end CoverProduct
