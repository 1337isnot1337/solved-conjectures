import WildNineSix
import WildRegular

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C)

/-- Lower bounds before considering a pair of exceptional extensions. -/
structure TenBounds (O : Finset V) : Prop where
  size : O.card = 7
  losing : ∀ x ∈ O, ¬ F.Winning x
  six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
    2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card
  one : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 1 → 8 ≤ (F.collisions S).card
  two : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card

structure TenStrong (O : Finset V) : Prop extends F.TenBounds O where
  five : ∀ X ⊆ O, X.card = 5 → 1 ≤ (F.collisions X).card
  mixed : ∀ X ⊆ O, X.card = 5 → (F.collisions X).card = 1 →
    ∀ e ∉ O, 3 ≤ (F.collisions (insert e X)).card

def TenFull (O : Finset V) : Prop :=
  ∀ c, (F.ends O c).card = 0 ∨ (F.ends O c).card = 6

def TenEmpty (O : Finset V) (e : V) : Prop :=
  e ∉ O ∧ ∀ x ∈ O, (F.ends O (F.colour e x)).card = 0

end WildFour.Factorization
