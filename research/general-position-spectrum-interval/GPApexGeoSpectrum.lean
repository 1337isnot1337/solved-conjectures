import GPApexGeoPath
import GPApexLeaf

/-! # The complete spectrum of the nine-vertex example -/

namespace GPInterval.Rank.Pair.Top.CycleLeaf
open Finset

/-- The graph has no Hamilton path, but deleting its leaf leaves one.
The full interval from three to nine is attained. -/
theorem spectrum (t : ℕ) :
    (∃ D, Orients graph D ∧ score D = t) ↔ 3 ≤ t ∧ t ≤ 9 := by
  rw [omitted_leaf_spectrum graph sym loopless 0 1 (by decide) leaf connected_path,
    full_capacity]
  simp only [nontraceable, imp_false]
  omega

end GPInterval.Rank.Pair.Top.CycleLeaf
