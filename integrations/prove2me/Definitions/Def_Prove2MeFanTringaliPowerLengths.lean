import Mathlib

namespace Prove2MeFanTringaliPowerLengths

open scoped Pointwise

variable {H : Type*} [Monoid H] [DecidableEq H]

def MeetsUnits (A : Finset H) : Prop :=
  ∃ a ∈ A, IsUnit a

def Atom (A : Finset H) : Prop :=
  A.Nonempty ∧ Irreducible A

def RestrictedAtom (A : Finset H) : Prop :=
  MeetsUnits A ∧ ¬ IsUnit A ∧
    ∀ B C : Finset H, MeetsUnits B → MeetsUnits C →
      A=B*C → IsUnit B ∨ IsUnit C

def lengths (A : Finset H) : Set ℕ :=
  {k | ∃ L : List (Finset H), (∀ B ∈ L, Atom B) ∧ L.prod=A ∧ L.length=k}

def restrictedLengths (A : Finset H) : Set ℕ :=
  {k | ∃ L : List (Finset H), (∀ B ∈ L, RestrictedAtom B) ∧ L.prod=A ∧ L.length=k}

end Prove2MeFanTringaliPowerLengths
