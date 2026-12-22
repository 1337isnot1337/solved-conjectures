import Conjectures.EightCycleQuadDiameter
import Conjectures.EightCycleQuadCounts

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} {T R S : A → B → Prop} {H : SimpleGraph (A ⊕ B)}
  {a x y z : A} {b c d : B} {h k n : ℕ}

variable [Fintype A] [Fintype B]

theorem realize (hh : 1 ≤ h)
    (bound : ∀ S : A → B → Prop, (∀ ⦃a b⦄, S a b → T a b) →
      Closed S → (arcs S).card ≤ h) :
    ∃ G : SimpleGraph (A ⊕ B), Bipartite G ∧ G.edgeFinset.card = (arcs T).card ∧
      ∀ H ≤ G, Ordinary H → H.edgeFinset.card ≤ h := by
  refine ⟨graph T,bipartite T,(arcs_card (T:=T) le_rfl).symm,?_⟩
  intro H sub o
  rcases le_or_gt H.edgeFinset.card 1 with small|big
  · exact small.trans hh
  rw [← arcs_card sub]
  exact bound _ (extract_sub sub) (closed_of_ordinary sub o big)

end
end EightCycle.Quad
