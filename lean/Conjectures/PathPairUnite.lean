import Conjectures.PathPairSplit
import Conjectures.PathPairMinimize

namespace PathPair.Packing
open Finset Function SimpleGraph Equiv
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V} {u : ℝ}

def CoversSmall (H : SimpleGraph V) (u : ℝ) : Prop :=
  ∀ (P : Type) [Fintype P] (x y : P → V), Injective (Sum.elim x y) →
    (Fintype.card P:ℝ) ≤ u → Routes H x y

theorem CoversSmall.relabel (h : CoversSmall H u) (f : Perm V) :
    CoversSmall (reindex H f) u := by
  intro P inst x y inj small
  have hi : Injective (Sum.elim (f ∘ x) (f ∘ y)) := by
    have e : Sum.elim (f ∘ x) (f ∘ y) = f ∘ Sum.elim x y := by
      funext i
      cases i <;> rfl
    rw [e]
    exact f.injective.comp inj
  have rt := (h P _ _ hi small).embed f.symm.toEmbedding
  simpa only [reindex,comp_def,coe_toEmbedding,symm_apply_apply] using rt

theorem unite (a : Main.Serves G u) (c : CoversSmall H u)
    (dis : Disjoint G.edgeSet H.edgeSet) : PathPairable (G ⊔ H) := by
  intro P inst x y inj
  obtain ⟨T,bound,hT⟩ := a P x y inj
  apply Routes.split_union T dis hT
  apply c _ _ _ (Main.restrict_injective inj Tᶜ)
  rw [Fintype.card_coe,card_compl,Nat.cast_sub (card_le_univ _)]
  exact bound

variable [Fintype V]

theorem together (a : Main.Serves G u) (c : CoversSmall H u)
    (room : 2 + 2*G.maxDegree*H.maxDegree < Fintype.card V) :
    ∃ W : SimpleGraph V, PathPairable W ∧ W.maxDegree ≤ G.maxDegree + H.maxDegree := by
  obtain ⟨f,dis⟩ := pack G H room
  obtain ⟨W,e⟩ : ∃ W : SimpleGraph V, W = G ⊔ reindex H f := ⟨_,rfl⟩
  refine ⟨W,?_, Main.join_bound W G (reindex H f) e le_rfl (reindex_degree H f)⟩
  rw [e]
  exact unite a (c.relabel f) dis

end
end PathPair.Packing
