import Conjectures.EightCycleModel

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

def fourPaths (R : A → B → Prop) (a z : A) : Finset (B × A × B) :=
  univ.filter fun (b,x,c) => b ≠ c ∧ x ≠ a ∧ x ≠ z ∧
    R a b ∧ R x b ∧ R x c ∧ R z c

structure GraphBounds (R : A → B → Prop) (h : ℕ) : Prop where
  two : ∀ {a x : A} {b c : B}, a ≠ x → R a b → R x b → R a c → R x c → b = c
  three : ∀ {a x y : A} {b c d : B}, ¬ R a b →
    R a c → R x c → R x b → R a d → R y d → R y b → c = d ∧ x = y
  left : ∀ a z, a ≠ z → (fourPaths R a z).card ≤ h
  right : ∀ b c, b ≠ c → (fourPaths (flip R) b c).card ≤ h

end
end EightCycle
