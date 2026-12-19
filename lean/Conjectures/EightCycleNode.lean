import Conjectures.EightCycleBlockBound
import Conjectures.EightCycleFourPath
import Conjectures.EightCycleDesign
import Conjectures.EightCycleBipartite

namespace EightCycle
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}

structure Node (Z M O : Type*) where
  root : Z
  tag : M × M
  copy : O

namespace Node

def equiv : (Z × (M × M) × O) ≃ Node Z M O where
  toFun := fun p => ⟨p.1,p.2.1,p.2.2⟩
  invFun := fun u => (u.root,u.tag,u.copy)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance [Fintype Z] [Fintype M] [Fintype O] : Fintype (Node Z M O) :=
  Fintype.ofEquiv _ equiv

instance [Nonempty Z] [Nonempty M] [Nonempty O] : Nonempty (Node Z M O) :=
  ⟨⟨Classical.arbitrary _,Classical.arbitrary _,Classical.arbitrary _⟩⟩

theorem eq {x y : Node Z M O} (h₁ : x.root = y.root) (h₂ : x.tag = y.tag)
    (h₃ : x.copy = y.copy) : x = y := by
  cases x
  cases y
  congr

theorem count [Fintype Z] [Fintype M] [Fintype O] : Fintype.card (Node Z M O) =
    Fintype.card Z * (Fintype.card M)^2 * Fintype.card O := by
  rw [← Fintype.card_congr equiv,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,sq,← mul_assoc]

end Node

structure Net (C Z F M I O K : Type*) [Field F] [AddCommGroup M] [Module F M] [Fintype M]
    (D R : ℕ) where
  B : Frame C Z
  S : System C F M D R
  delta : C → I → M × M
  inj : ∀ i, Injective (delta i)
  loc : ∀ i u, delta i u ∈ S.line i
  rel : I → O → Prop
  paint : (M × M) × (M × M) → K

end
end EightCycle
