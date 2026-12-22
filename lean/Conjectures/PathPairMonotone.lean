import Conjectures.PathPairDefs

/-! Adding edges preserves a routing. Complete graphs route each pair by
the edge joining its terminals. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V}

theorem PathPairable.mono (h : PathPairable G) (sub : G ≤ H) : PathPairable H := by
  intro I _ x y inj
  obtain ⟨p,path,dis⟩ := h I x y inj
  have rem (i : I) : ∀ e ∈ (p i).edges, e ∈ H.edgeSet :=
    fun _ he => edgeSet_mono sub ((p i).edges_subset_edgeSet he)
  refine ⟨fun i => (p i).transfer H (rem i),fun i => (Walk.isPath_transfer _).mpr (path i),?_⟩
  intro i j ne e
  simp only [Walk.edges_transfer]
  exact dis i j ne e

theorem pairable_top : PathPairable (⊤ : SimpleGraph V) := by
  intro I _ x y inj
  have sep (i j : I) : x i ≠ y j := fun eq => by
    have same : (Sum.inl i : I ⊕ I) = .inr j := inj eq
    cases same
  have adj (i : I) : (⊤ : SimpleGraph V).Adj (x i) (y i) :=
    (top_adj _ _).mpr (sep i i)
  refine ⟨fun i => (adj i).toWalk,fun i => (adj i).isPath_toWalk,?_⟩
  intro i j ne e hi hj
  simp only [Adj.edges_toWalk,List.mem_singleton] at hi hj
  rcases Sym2.eq_iff.mp (hi.symm.trans hj) with eq|eq
  · have same : (Sum.inl i : I ⊕ I) = .inl j := inj eq.1
    exact ne (Sum.inl.inj same)
  exact sep i j eq.1

end
end PathPair
