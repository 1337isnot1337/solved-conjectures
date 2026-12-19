import Conjectures.RuzsaBlocksAssembly
import Conjectures.RuzsaUniformColoringSelection
import Conjectures.RuzsaUniformDensityFourTerm

/-! Unconditional endpoints for the coloring theorem, the finite-family
density theorem and Ruzsa's question in its original Fourier formulation. -/

namespace Conjectures.Ruzsa
open RuzsaUniform Filter Finset
open scoped Topology

/-- The selector at scale k feeds the block construction, with padding. -/
theorem selector : Blocks.PowerSelector := by
  refine ⟨10,2,fun k hk => ?_⟩
  obtain ⟨T,ht,hd⟩ := Coloring.selection k hk
  refine ⟨T,fun A => (ht A).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by omega : 0 < k) (by decide : 25 ≤ 26))),fun A B hab hcard => ?_⟩
  obtain ⟨i,hi⟩ := hd A B hab hcard
  exact ⟨i,(mem_inter.mp hi).1,mem_union.mp (mem_inter.mp hi).2⟩

/-- At most one repeated pair on the part of any bounded progression in
the interval, with at most exp(C log N / log log N) colors. -/
theorem coloring : ColoringTheorem := Blocks.coloring_of_selector selector

/-- Every increasing pattern of the given length in the fixed family has
small density in the same sequence of sets. All cyclic orders occur. -/
theorem uniformProgressions {k : ℕ} (hk : 4 ≤ k)
    {T : Type*} [Fintype T] [Nonempty T] (a : T → Fin k → ℤ)
    (ha : ∀ t, StrictMono (a t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ α : ℝ in 𝓝[>] 0,
      Realizes (k-2) α (α ^ (c * Real.log (Real.log (1/α)))) a :=
  density_of_coloring coloring hk a ha

/-- Croot and Lev, Problem 3.2, with the sum over nonzero frequencies. -/
theorem ruzsa : RuzsaProblem := ruzsa_of_coloring coloring

end Conjectures.Ruzsa
