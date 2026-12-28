import Mathlib

namespace Prove2MeShatteredSystems

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Meeting {n : ℕ} (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def MaximalMeeting {n : ℕ} (F : Family n) : Prop :=
  Meeting F ∧ ∀ G : Family n, F ⊆ G → Meeting G → G = F

def Blocks {n : ℕ} (r : ℕ) (M : Family n) : Prop :=
  (∀ B ∈ M, B.card = r) ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

def Shatters {n : ℕ} (F M : Family n) : Prop :=
  ∀ S : Finset (Fin n), S ⊆ M.biUnion id → (∀ B ∈ M, (S ∩ B).card = 1) →
    ∃ A ∈ F, A ∩ M.biUnion id = S

end Prove2MeShatteredSystems
