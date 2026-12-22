import Conjectures.EightCycleQuadClosed

namespace EightCycle.Quad
open Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

def Bound (R : A → B → Prop) (h k : ℕ) :=
  ∀ S : A → B → Prop, (∀ ⦃x b⦄, S x b → R x b) → Closed S → ∀ x,
    k ≤ (links S x).card → (links S x).card * (farSet S x).card ≤ 4*h+4*k^2

end EightCycle.Quad
