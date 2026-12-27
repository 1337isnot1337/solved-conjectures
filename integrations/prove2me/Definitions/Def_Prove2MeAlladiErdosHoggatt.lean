import Mathlib

namespace Prove2MeAlladiErdosHoggatt

def Avoids (S : Set ℕ+) (c : ℕ+ → Bool) : Prop :=
  ∀ x y : ℕ+, x ≠ y → x + y ∈ S → c x ≠ c y

def Avoidable (S : Set ℕ+) : Prop :=
  ∃ c : ℕ+ → Bool, Avoids S c

def SaturatedForSums (S : Set ℕ+) : Prop :=
  Avoidable S ∧ ∀ m : ℕ+, 2 < m → m ∉ S → ¬ Avoidable (insert m S)

def HasUniquePartition (S : Set ℕ+) : Prop :=
  ∃ c : ℕ+ → Bool, Avoids S c ∧
    ∀ d : ℕ+ → Bool, Avoids S d → d = c ∨ d = (fun n => Bool.not (c n))

def closedLengths (S : Set ℕ+) : Set ℕ :=
  {n | ∀ T : Set ℕ, 0 ∈ T → 1 ∈ T →
    (∀ s : ℕ+, s ∈ S → (s : ℕ) - 1 ∈ T) →
    (∀ a b : ℕ, a ∈ T → b ∈ T → a < b → b < 2 * a → 2 * a - b ∈ T) →
    n ∈ T}

end Prove2MeAlladiErdosHoggatt
