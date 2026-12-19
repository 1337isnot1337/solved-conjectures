import Conjectures.PostageNetwork

namespace Postage.Place.Stage.Net
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


def inside (f : G.Edge) := univ.filter fun i => N.F i = f
def taken (f : G.Edge) := (N.inside f).image N.loc
def outside (f : G.Edge) := univ \ N.taken f
def piece (f : G.Edge) := (N.outside f).map (G.lab f)
def groups := N.family.image N.piece

theorem belonging (hf : f ∈ N.family) : N.piece f ∈ N.groups := mem_image_of_mem _ hf

theorem incident {i : Fin h} (hi : i ∈ N.inside f) :
    G.vertex e i = G.vertex f (N.loc i) := by rw [N.links,(mem_filter.mp hi).2]

theorem loc_inj (f : G.Edge) : Set.InjOn N.loc (N.inside f) := by
  intro i hi j hj he
  apply G.vertex_inj e
  rw [N.incident hi,N.incident hj,he]

theorem piece_size (f : G.Edge) : (N.piece f).card + (N.inside f).card = h := by
  have ht := card_sdiff_add_card_eq_card (subset_univ (N.taken f))
  rw [card_univ,Fintype.card_fin] at ht
  rw [piece,card_map,outside]
  simpa only [taken,card_image_of_injOn (N.loc_inj f)] using ht

theorem piece_nonempty (hf : f ∈ N.family) : (N.piece f).Nonempty := by
  obtain ⟨i,hi⟩ := N.misses hf
  have hn : N.inside f ≠ univ := fun he =>
    hi (mem_filter.mp (show i ∈ N.inside f by rw [he];exact mem_univ _)).2
  have hc := (card_lt_iff_ne_univ _).mpr hn
  rw [Fintype.card_fin] at hc
  have hz := N.piece_size f
  exact card_pos.mp (by omega)

theorem piece_small (hf : f ∈ N.family) : (N.piece f).card < h := by
  have hp : 0 < (N.inside f).card := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hf
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  have hz := N.piece_size f
  omega

theorem avoids (hf : f ∈ N.family) (i : Fin h) : G.lab e i ∉ N.piece f := by
  intro ha
  obtain ⟨j,hj,he⟩ := mem_map.mp ha
  have hv : G.lab f j = G.lab (N.F i) (N.loc i) :=
    he.trans (congrArg Prod.fst (N.links i))
  have hf' := N.distinct hf (N.mem i) hv
  rw [← hf'] at hv
  exact (mem_sdiff.mp hj).2 (mem_image.mpr ⟨i,
    mem_filter.mpr ⟨mem_univ _,hf'.symm⟩,((G.lab f).injective hv).symm⟩)

end
end Postage.Place.Stage.Net
