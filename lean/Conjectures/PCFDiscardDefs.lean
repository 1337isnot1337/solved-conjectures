import Conjectures.PCFRoundValid
import Conjectures.PCFProbTail

/-! Bad vertices include holes and those colored after the first J choices.
Within a round we also count all repetitions inside the test. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C]

def lateAt (A : V → Finset C) (J : ℕ) (ω : Tape V C) (x : V) (c : C) : Prop :=
  Sum.inl c ∉ early (liftSet V (A x)) J (ω x)

def trouble (A : V → Finset C) (J : ℕ) (ω : Tape V C) (g : V → Option C) (U : Finset V) :=
  U.filter fun x => g x = none ∨ ∃ c, g x = some c ∧ lateAt A J ω x c

namespace Discard

structure Rates (ε : ℝ) (Q R J : ℕ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/1000
  order_pos : 0 < Q
  rounds_pos : 0 < R
  steps : 1/(R:ℝ) ≤ ε^4
  early : 8 ≤ ε^2*J

variable [DecidableEq V] [DecidableEq C]

/-- L contains the available lists. B contains the neighbor colors
to avoid among proposals fixed before exposing the slot S. -/
structure Slot (ε : ℝ) (n Q R J : ℕ) (A L : V → Finset C)
    (B : V → Finset (Option C)) (S : Finset V) : Prop extends Rates ε Q R J where
  size : (S.card:ℝ) ≤ 3*n/R
  le : n ≤ Q
  lists : ∀ x ∈ S, (A x).card = Q
  sub : ∀ x ∈ S, L x ⊆ A x
  spare : ∀ x ∈ S, ε/2*Q ≤ ((L x).card:ℝ)
  outside : ∀ x ∈ S, ((B x).card:ℝ) ≤ 2*Q/R

def Lost (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) (ω : Tape V C) (x : V) : Prop :=
  (∃ c, select (L x) (ω x) = some c ∧ lateAt A J ω x c) ∨
    select (L x) (ω x) ∈ B x ∨
    ∃ y ∈ S.erase x, select (L y) (ω y) = select (L x) (ω x)

def losses (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) (ω : Tape V C) := S.filter (Lost A L B J S ω)

end Discard

end
end PCF
