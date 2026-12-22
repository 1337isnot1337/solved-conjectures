import Definitions.Def_Prove2MeFiniteDeletion

open Prove2MeFiniteDeletion

theorem Prove2MeFiniteDeletion.exact_jump (h : ℕ) (hh : 4 ≤ h) :
    ∃ A : Set ℕ, 0 ∈ A ∧ sidon A ∧ exactOrder h A ∧
      ∀ B : Finset ℕ, B.Nonempty → (↑B : Set ℕ) ⊆ A →
        exactOrder (h+2) (A \ (↑B : Set ℕ)) := by sorry
