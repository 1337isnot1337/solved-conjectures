import Conjectures.DukeErdosRodlTenCycles
import Conjectures.TenCycleSphere
import Conjectures.TenCycleTriangle

/-! The unsampled line system for Duke–Erdős–Rödl. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset
open scoped Classical

/-- Vectors replace the base expansion in Section 1. With intercepts in a
`T`-box, the point box has side `2*T`. Choosing the smaller power `s`
makes the two cardinalities exact. -/
theorem supply (k r T s : ℕ) (hk : 16 ≤ k) (hr : 2*k ≤ r) (ht : r * r^k ≤ T)
    (hs : s = r^(k*(k-2)-1)) :
    ∃ (P Λ : Type) (_ : Fintype P) (_ : Fintype Λ) (pts : Λ → Finset P),
      LineHyp pts r ∧ Fintype.card P = r * (2*T)^k ∧ Fintype.card Λ = T^k*s ∧
      ∀ a, (univ.filter (fun L => a ∈ pts L)).card ≤ s := by
  obtain ⟨S, size, equal⟩ := sphere hk hr hs
  refine ⟨Ground k r T, Beam T S, inferInstance, inferInstance, linePts ht, ?_, ?_, ?_, ?_⟩
  · exact ⟨line_size ht, fun _ _ _ _ => line_linear,
      fun _ _ _ _ _ _ => no_triangle equal⟩
  · simp [Ground, Vec]
  · simp [Beam, Vec, size]
  · intro a
    convert (line_degree ht S a).trans size.le using 1
    congr

end DukeErdosRodlTenCycles.Sample
