import Definitions.Def_Prove2MeLambieHansonUhrikStrongGuessing

open Prove2MeLambieHansonUhrikStrongGuessing

open scoped BigOperators

theorem Prove2MeLambieHansonUhrikStrongGuessing.stationary_fibers :
    ∃ C : O → ℕ → O, LadderSystem C ∧
    ∀ width : ℕ → ℕ, ∀ words : ℕ → List Bool, ValidTypes width words → BoundedTypes words →
      ∀ color : O → ℕ, ∃ k : ℕ, ∃ A B : Set O, Stationary A ∧ Stationary B ∧ Disjoint A B ∧
        ∃ a b : Fin (width k) → O,
          (∀ α ∈ A, Limit α ∧ color α=k ∧ ∀ i : Fin (width k), C α i.val=a i) ∧
          (∀ β ∈ B, Limit β ∧ color β=k ∧ ∀ i : Fin (width k), C β i.val=b i) ∧
          (Interleaves a b (words k) ∨ Interleaves b a (words k)) := by sorry
