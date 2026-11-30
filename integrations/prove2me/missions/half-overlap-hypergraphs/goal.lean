import Definitions.Def_Prove2MeHalfOverlap

open Prove2MeHalfOverlap

open scoped BigOperators Classical

theorem Prove2MeHalfOverlap.uniform_half_overlap (n : ℕ) (hn : 2 ≤ n) :
    ∃ (E : Set (Finset Vertices)),
      Cardinal.mk ↥E = Cardinal.aleph 2 ∧
      (∀ e ∈ E, e.card = 2*n) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ n) ∧
      (∃ c : Vertices → Colors, Proper E c) ∧
      ¬ ∃ c : Vertices → ℕ, Proper E c := by sorry
