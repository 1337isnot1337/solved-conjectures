import Definitions.Def_Prove2MeStrongWriteOnceMemory

open Prove2MeStrongWriteOnceMemory

open scoped BigOperators

theorem Prove2MeStrongWriteOnceMemory.efficient_capacity :
    ∃ K : ℕ → ℕ → ℕ → ℕ,
      UniformCode K ∧
      (∀ n S W : ℕ, S ≤ n → W ≤ S →
        (K n S W : ℝ) ≤ log2 (S.choose W) ∧ (W=0 ∨ W=S → K n S W=0)) ∧
      (∀ wₛ wₓ : ℝ, 0 < wₓ → wₓ < wₛ → wₛ ≤ 1 →
        ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 16 ≤ N ∧ ∀ n : ℕ, N ≤ n →
          let S := ⌊wₛ*n⌋₊
          let W := ⌊wₓ*n⌋₊
          (S : ℝ)*entropy ((W : ℝ)/S)-C*n*log2 (log2 n)/log2 n ≤ (K n S W : ℝ)) := by sorry
