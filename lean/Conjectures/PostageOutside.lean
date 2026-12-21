import Conjectures.PostagePieces
import Conjectures.PostageHigher

namespace Postage.Place.Stage.Net
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


theorem word_exists :
    ∃ x : Joint.Words N.groups X, ∀ f ∈ N.family, ∀ j ∈ N.outside f,
      Joint.term G.A x (G.lab f j) = G.A.mark (G.lab f j) (f.2.2.val j) := by
  have hw (v : Joint.Place N.groups) :
      ∃ y : X, ∀ f ∈ N.family, ∀ j, G.lab f j = v.val → y = f.2.2.val j := by
    obtain ⟨a,ha,hv⟩ := mem_biUnion.mp v.property
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    obtain ⟨i,_,hi⟩ := mem_map.mp hv
    refine ⟨g.2.2.val i,?_⟩
    intro f hf j hj
    have he := hi.trans hj.symm
    have hgf := N.distinct hg hf he
    subst f
    rw [(G.lab g).injective he]
  choose x hx using hw
  refine ⟨x,?_⟩
  intro f hf j hj
  have hv := Joint.member (N.belonging hf) (mem_map_of_mem (G.lab f) hj)
  rw [Joint.term,dite_eq_left hv,hx _ f hf j rfl]

theorem inside_value (f : G.Edge) :
    (∑ i ∈ N.taken f, (G.mark ω (G.vertex f i) : G.Cell)) =
      ∑ i ∈ N.inside f, (G.mark ω (G.vertex e i) : G.Cell) := by
  rw [taken,sum_image (N.loc_inj _)]
  exact sum_congr rfl fun i hi => by rw [N.incident hi]

theorem split_value (x : Joint.Words N.groups X)
    (hx : ∀ f ∈ N.family, ∀ j ∈ N.outside f,
      Joint.term G.A x (G.lab f j) = G.A.mark (G.lab f j) (f.2.2.val j))
    (hf : f ∈ N.family) :
    (G.value ω f : G.Cell) =
      (∑ i ∈ N.inside f, (G.mark ω (G.vertex e i) : G.Cell)) +
      (∑ v ∈ N.piece f, G.part ω v) + G.up (Joint.score G.A x (N.piece f)) := by
  rw [G.value_mod,← sum_sdiff (subset_univ (N.taken f)),N.inside_value,
    add_comm,add_assoc,Joint.score,Int.cast_sum,map_sum,← sum_add_distrib,piece,sum_map]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [G.mark_mod,hx _ hf _ hj]
  rfl

end
end Postage.Place.Stage.Net
