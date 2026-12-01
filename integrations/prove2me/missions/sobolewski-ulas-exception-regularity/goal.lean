import Definitions.Def_Prove2MeBinaryPartitionExceptionEnumeration

open Prove2MeBinaryPartitionExceptionEnumeration

open scoped BigOperators

theorem Prove2MeBinaryPartitionExceptionEnumeration.nonregular_in_every_base :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f=exceptionIndices ∧
      ∀ m : ℕ, 2 ≤ m → ¬ Regular m (fun n => (f n : ℤ)) := by sorry
