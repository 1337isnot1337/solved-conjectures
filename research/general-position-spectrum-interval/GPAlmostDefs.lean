import GPApexLeafPath
import GPApexFull

/-! # Directed distances along a path missing one vertex -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V]

/-- The path goes forward, each chord backward. -/
def Step (U : Arcs V) (P : Finset V) (r : V → ℕ) : Arcs V := fun a b =>
  a ∈ P ∧ b ∈ P ∧ U a b ∧ r b ≤ r a + 1 ∧ r b + 1 ≠ r a

/-- Reach y from a using P until the last edge, within n steps. -/
def Via (U : Arcs V) (P : Finset V) (r : V → ℕ) (a y : V) (n : ℕ) : Prop :=
  ∃ j ∈ P, U j y ∧ ∃ l, l + 1 ≤ n ∧ Walk (Step U P r) l a j

/-- Start at y and continue through P to a, within n steps. -/
def Enter (U : Arcs V) (P : Finset V) (r : V → ℕ) (y a : V) (n : ℕ) : Prop :=
  ∃ j ∈ P, U y j ∧ ∃ l, l + 1 ≤ n ∧ Walk (Step U P r) l j a

/-- The path P together with x admits a directed walk of length n from
a to some neighbour of z on P. The edge to z is excluded. -/
def Hit (U : Arcs V) (P : Finset V) (r : V → ℕ) (x z a : V) (n : ℕ) : Prop :=
  ∃ j ∈ P, U z j ∧ Walk (Step U (insert x P) r) n a j

def LeastHit (U : Arcs V) (P : Finset V) (r : V → ℕ) (x z a : V) (n : ℕ) : Prop :=
  Hit U P r x z a n ∧ ∀ l, Hit U P r x z a l → n ≤ l

/-- In the cut pointing into P, there is a short route to a from
each of the clique vertices other than x. -/
def Access (U : Arcs V) (X P : Finset V) (r : V → ℕ) (x a : V) (d : ℕ) : Prop :=
  ∀ y ∈ X.erase x, Enter U P r y a d

/-- The last neighbour of z on P. -/
structure LastHit (U : Arcs V) (P : Finset V) (r : V → ℕ) (z c : V) : Prop where
  mem : c ∈ P
  adj : U z c
  last : ∀ j ∈ P, U z j → r j ≤ r c

/-- The distances forced by the outward cut. -/
structure OutDist (U : Arcs V) (X P : Finset V) (r : V → ℕ) (x z c : V) (D : ℕ) : Prop where
  least : LeastHit U P r x z x D
  via : ∀ a ∈ P, r a ≤ r c → ∃ d f, Two.Geo (Step U (insert x P) r) x a d ∧
    Hit U P r x z a f ∧ d + f = D
  late : ∀ y ∈ X.erase x, ∃ l ∈ P, U l y ∧ r c < r l

/-- The distances forced by the inward cut. -/
structure InDist (U : Arcs V) (X P : Finset V) (r : V → ℕ) (x z c : V) : Prop where
  some : ∃ a ∈ P, r a < r c ∧ ∃ d, Two.Geo (Step U (insert x P) r) x a d ∧ Access U X P r x a d
  lower : ∀ a ∈ P, r a < r c → ∀ d, Two.Geo (Step U (insert x P) r) x a d →
    Access U X P r x a d → ∀ n, Enter U P r z a n → 1 + P.card - r c + d ≤ n

end GPInterval.Rank.Pair.Top
