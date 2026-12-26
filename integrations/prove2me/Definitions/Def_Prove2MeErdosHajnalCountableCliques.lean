import Mathlib

namespace Prove2MeErdosHajnalCountableCliques

noncomputable abbrev omegaOne : Ordinal.{0} := Ordinal.omega 1

abbrev Below (α : Ordinal.{0}) := {i : Ordinal.{0} // i < α}

abbrev PairMarking (k : ℕ) (α : Ordinal.{0}) :=
  ∀ i j : Below α, i < j → Option (Fin k)

def HasClique {k : ℕ} {β : Ordinal.{0}} (G : PairMarking k β)
    (S : Set (Below β)) (α : Ordinal.{0}) (accept : Option (Fin k) → Prop) : Prop :=
  ∃ (f : Below α → Below β) (hf : StrictMono f), (∀ i, f i ∈ S) ∧
    ∀ (i j : Below α) (h : i < j), accept (G (f i) (f j) (hf h))

def AvoidsOmegaPlusTwo {β : Ordinal.{0}} (G : PairMarking 2 β) : Prop :=
  ∀ c : Fin 2, ¬ HasClique G Set.univ (Ordinal.omega 0 + 2) (· = some c)

def ContainsInduced {α β : Ordinal.{0}} (G : PairMarking 2 β)
    (S : Set (Below β)) (H : PairMarking 2 α) : Prop :=
  ∃ (f : Below α → Below β) (hf : StrictMono f), (∀ i, f i ∈ S) ∧
    ∀ (i j : Below α) (h : i < j), G (f i) (f j) (hf h) = H i j h

end Prove2MeErdosHajnalCountableCliques
