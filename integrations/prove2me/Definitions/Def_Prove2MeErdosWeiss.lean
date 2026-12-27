import Mathlib

open Filter
open scoped NNReal ENNReal Topology

namespace Prove2MeErdosWeiss

def IsStrictPair (a x : ℕ → ℝ≥0) : Prop :=
  (∀ i, 0 < a i ∧ 0 < x i) ∧
  StrictMono a ∧ Tendsto a atTop atTop ∧
  StrictAnti x ∧ Tendsto x atTop (𝓝 0)

noncomputable def cost (a x : ℕ → ℝ≥0) (σ : Equiv.Perm ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, ((a i * x (σ i) : ℝ≥0) : ℝ≥0∞)

def HasDivergentNullProducts (a x : ℕ → ℝ≥0) : Prop :=
  ∃ n m : ℕ → ℕ, StrictMono n ∧ StrictMono m ∧
    Tendsto (fun k => a (n k) * x (m k)) atTop (𝓝 0) ∧
    (∑' k : ℕ, ((a (n k) * x (m k) : ℝ≥0) : ℝ≥0∞)) = ⊤

end Prove2MeErdosWeiss
