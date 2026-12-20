import Conjectures.UlamDefs

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- For each position in the second list, record the matching positions
in the first list separately for the two coordinates. -/
abbrev Pattern (r : ℕ) := Fin r → Option (Fin r) × Option (Fin r)

def copied (p : Pattern r) (j : Fin r) : Prop :=
  ∃ i, p j = (some i,some i)

def single (p : Pattern r) (j : Fin r) : Prop :=
  (p j).1.isSome ≠ (p j).2.isSome

def crossed (p : Pattern r) (j : Fin r) : Prop :=
  ∃ i k, i ≠ k ∧ p j = (some i,some k)

def copies (p : Pattern r) := (univ.filter (copied p)).card

def singles (p : Pattern r) := (univ.filter (single p)).card

def crosses (p : Pattern r) := (univ.filter (crossed p)).card

def Distinct (a : Fin r → Option (Fin r)) : Prop :=
  ∀ i j k, a i = some k → a j = some k → i = j

def Proper (p : Pattern r) :=
  Distinct (fun j => (p j).1) ∧ Distinct (fun j => (p j).2)

def points (p : Pattern r) := 2*copies p + singles p + 2*crosses p

end
end Ulam.Moment
