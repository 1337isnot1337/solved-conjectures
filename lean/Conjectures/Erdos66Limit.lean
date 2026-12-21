module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraSymmetry
public import Conjectures.Erdos66Construction
public import Conjectures.Erdos66Conventions
public import Conjectures.Erdos66RemoteFar

/-! # Erdős problem 66

The same set works on the whole tail. All the statements below expose
the count, denominator, source filter and target filter explicitly. -/

@[expose] public section
open Finset Filter
open scoped Classical Topology

namespace Erdos66

/-- Any prescribed positive limit for the ordered representation function. -/
theorem prescribed_ordered (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨B,A,ht,hA⟩ := grids c
  exact Experiment.limit hc ht hA (Experiment.far hc ht hA)

/-- The same count as a cardinality in the full product, with infinitude explicit. -/
theorem prescribed_ncard (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦
        ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard : ℝ) / Real.log n)
        atTop (𝓝 c) := by
  obtain ⟨A,hpos,h⟩ := prescribed_ordered c hc
  refine ⟨A,infinite_of_ordered hc h,hpos,?_⟩
  simpa only [ordered_eq_ncard] using h

/-- Unordered pairs, retaining the diagonal. -/
theorem prescribed_unordered (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  prescribed_unordered_of_prescribed_ordered prescribed_ordered c hc

/-- Unordered pairs of distinct summands. -/
theorem prescribed_strict (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A,ha,h⟩ := prescribed_ordered (2*c) (mul_pos two_pos hc)
  exact ⟨A,ha,by simpa using strict_of_ordered h⟩

/-- Existence in the positive-integer, positive-limit convention. -/
theorem erdos_66_positive :
    ∃ A : Set ℕ, ∃ c : ℝ, 0 < c ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  positive_limit_of_prescribed prescribed_ordered

/-- The nonzero-limit question with the ordered convolution expanded. -/
theorem erdos_66_expanded :
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) :=
  original_of_prescribed prescribed_ordered

end Erdos66
