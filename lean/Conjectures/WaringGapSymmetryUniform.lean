import Conjectures.WaringGapSymmetry
import Conjectures.WaringUpstream.D5.S3.Arith.Additive.BenfieldLippard.PositiveFixedLength

namespace WaringGapSymmetryCore

/-- The cofinite representation theorem in the repository's offset convention. -/
theorem cofinite_representations (e : Nat) (he : 2 ≤ e) :
    ∃ j N, ∀ n, N ≤ n → Represents e j n := by
  obtain ⟨j, _, N, hN⟩ := BenfieldLippard.eventual_fixed_length e he
  refine ⟨j, N, fun n hn => ?_⟩
  obtain ⟨f, hpos, hsum⟩ := hN (j + n) (by omega)
  refine ⟨List.ofFn f, List.length_ofFn, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact hpos i
  · rw [← List.ofFn_comp' f (fun m => m ^ e), List.sum_ofFn]
    exact hsum.symm

/-- For each witness exponent, a single cutoff works for the entire gap set. -/
theorem source_symmetry_counterexample (e : Nat) (he : e = 64 ∨ e = 128) :
    ∃ (F t : Nat) (B : List Nat),
      Stabilizes e (fun n => n ∈ B) ∧ B.Nodup ∧
        F ∈ B ∧ (∀ n, n ∈ B → n ≤ F) ∧ t < F ∧ t ∈ B ∧ F - t ∈ B ∧
        F + 1 < 2 * B.length := by
  have h : 2 ≤ e := by rcases he with rfl | rfl <;> decide
  exact uniformly_stabilized_counterexample e he (cofinite_representations e h)

end WaringGapSymmetryCore
