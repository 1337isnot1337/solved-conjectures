import Conjectures.EightCycleWords
import Mathlib.Data.ZMod.Basic

namespace EightCycle.Base
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}

variable [CommRing F]

def reflect (a : F) (x : F × F) :=
  let d := x.2 - a*x.1
  let u := x.1 + 6*d
  (u,a*u-d)

theorem invol (a : F) : Involutive (reflect a) := by
  intro x
  apply Prod.ext <;> simp only [reflect] <;> ring

def combine (a b : F) (x y : F × F) := (a*x.1+b*y.1,a*x.2+b*y.2)

theorem linear (c a b : F) (x y : F × F) :
    reflect c (combine a b x y) = combine a b (reflect c x) (reflect c y) := by
  apply Prod.ext <;> simp only [combine,reflect] <;> ring

def State (F : Type*) [CommRing F] :=
  {g : F × F → F × F // Injective g ∧
    ∀ a b x y, g (combine a b x y) = combine a b (g x) (g y)}

instance : Nonempty (State F) := ⟨⟨id,injective_id,fun _ _ _ _ => rfl⟩⟩

instance [Fintype F] : Fintype (State F) := by unfold State; infer_instance

def move (i : F) (g : State F) : State F :=
  ⟨fun x => g.val (reflect i x), g.property.1.comp (invol i).injective,
    fun a b x y => by dsimp only; rw [linear,g.property.2]⟩

theorem undo (i : F) : Involutive (move i) := by
  intro g
  apply Subtype.ext
  funext x
  exact congrArg g.val (invol i x)

theorem state_size [Fintype F] : Fintype.card (State F) ≤ (Fintype.card F)^4 := by
  let g := fun s : State F => (s.val (1,0),s.val (0,1))
  have hi : Injective g := by
    intro s t he
    have he' := Prod.mk.inj he
    apply Subtype.ext
    funext x
    have h : combine x.1 x.2 (1,0) (0,1) = x := by simp [combine]
    change s.val x = t.val x
    rw [← h,s.property.2,t.property.2,he'.1,he'.2]
  have ht := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_prod] at ht
  exact ht.trans (le_of_eq (by ring))

end
end EightCycle.Base
