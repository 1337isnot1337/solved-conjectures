import Mathlib

namespace Prove2MeAlmironMoyanoWilfGap

def Tail (S : Set ℕ) (c : ℕ) : Prop := ∀ n : ℕ, c ≤ n → n ∈ S

def Semigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) ∧ ∃ c : ℕ, Tail S c

noncomputable def conductor (S : Set ℕ) : ℕ := sInf {c | Tail S c}
noncomputable def multiplicity (S : Set ℕ) : ℕ := sInf {m | 0 < m ∧ m ∈ S}
noncomputable def leftCount (S : Set ℕ) : ℕ := Set.ncard (S ∩ Set.Iio (conductor S))

noncomputable def wilfValue (S : Set ℕ) (k : ℕ) : ℤ :=
  (k : ℤ)*(leftCount S : ℤ)-(conductor S : ℤ)

def GapModule (S : Set ℕ) (g : ℕ) : Set ℕ := S ∪ {x | ∃ s ∈ S, x=g+s}

def T (m : ℕ) : Set ℕ := {0} ∪ Set.Icc m (2*m-2) ∪ Set.Ici (2*m)

end Prove2MeAlmironMoyanoWilfGap
