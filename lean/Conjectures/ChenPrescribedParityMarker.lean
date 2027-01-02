import Conjectures.ChenPrescribedParityMarker.CongestionTwo
import Conjectures.ChenPrescribedParityMarker.CoverLowerBound
import Conjectures.ChenPrescribedParityMarker.Mission

/-!
# Chen's prescribed-parity exact-one-marker conjecture

This is a formalization of the results in `results/chen-prescribed-parity-exact-one-marker`.  The
main results are

* `parity_packing_or_cover` (in `Statement`): for every `t` there is a bound such that every finite
  graph with disjoint terminal pairs and one prescribed parity for each pair has either simple paths
  of the prescribed parities for `t` different pairs, with at most two paths through each vertex, or
  a set of at most `bound` vertices that meets all such paths;
* `marker_packing_or_cover` (in `Cycles`): the same for cycles that use exactly one marker edge;
* `parity_free_packing_or_cover` (in `Statement`): the same for all simple paths;
* `signed_packing_or_cover` (in `Signed`): the same for sums of edge bits and shared terminals;
* `subdivided_grid`, `congestion_one_fails`, `marker_congestion_one_fails` (in `CongestionTwo`): at
  most one path through each vertex is not enough, even if all demands ask for even paths;
* `plain_grid`, `subdivided_grid_no_packing` (in this file): the same for the grid without subdivision,
  and the failure of packings with congestion one;
* `Mission.parity_packing_or_cover`: the formalization goal of the repository for this result;
* `covers_iff_meets_odd_cycles`, `packing_bound` (in `OddCycles`), `cover_lower_bound`,
  `bound_lower_bound` (in `CoverLowerBound`): the bound is at least of order `t log t`.

No published theorem is assumed.  The proof of `parity_packing_or_cover` is not the one in the text
`PROOF.md`, which uses the structure theorem of Huynh, Joos and Wollan and the theorem that a tangle
gives a wall.  Here a counterexample gives a haven (`Parity`).  If the terminals of `t` demands are
not independent in it for any choice of the demands, a sunflower argument gives disjoint paths.
Otherwise a maximum cut of a mesh of rows and columns gives a two-colouring that keeps a large mesh
(`Mesh`, `Colour`), and a theorem of Gallai type (`OddPaths`, proved from Tutte's theorem) leaves two
cases.  If there are many disjoint paths between rows that do not fit the colouring, they serve as
parity switches: they are linked with the terminals (`Linking`), made disjoint from many rows
(`Exchange`) and used in the routing (`Routing`, `FreeCase`).  If a bounded set meets all such paths,
then `Hitting` applies the parity-free theorem outside the large part.

The modules `Conn`, `Haven`, `Minor` and `Free` are ported from the proof of the parity-free theorem
by Jaaaayden in `integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean`.
-/

namespace ChenPrescribedParityMarker

/-- The grid itself, without subdivision and for all simple paths: two paths for different demands
always have a common vertex, and a set that meets all simple paths has at least `n / 2` vertices. -/
theorem plain_grid (n : ℕ) :
    (∀ i j, i ≠ j → ∀ (p : (Grid n (n + 2)).Walk (gridPairs n (i, false)) (gridPairs n (i, true)))
      (q : (Grid n (n + 2)).Walk (gridPairs n (j, false)) (gridPairs n (j, true))),
      ∃ v, v ∈ p.support ∧ v ∈ q.support) ∧
    ∀ S : Finset (Fin n × Fin (n + 2)),
      (∀ (i : Fin n) (p : (Grid n (n + 2)).Walk (gridPairs n (i, false)) (gridPairs n (i, true))),
        p.IsPath → ∃ v ∈ S, v ∈ p.support) → n ≤ 2 * S.card := by
  refine ⟨fun i j hij p q => grid_pairs_cross hij p q, fun S hS => ?_⟩
  by_contra h
  obtain ⟨i, P, hP, hPS⟩ := grid_cover S (by omega)
  obtain ⟨v, hv, hvP⟩ := hS i P hP
  exact hPS v hv hvP

/-- With at most one path through each vertex there are never two eligible paths for different
demands in the subdivided grid. -/
theorem subdivided_grid_no_packing (n : ℕ) :
    ¬ Packing (SubGrid n) (subGridPairs n) (fun _ => true) 2 1 := by
  rintro ⟨I, P, hP, hc⟩
  obtain ⟨v, hv0, hv1⟩ := (subdivided_grid n).2.1 (I 0) (I 1)
    (fun h => by simpa using I.injective h) (P 0) (P 1) (hP 0) (hP 1)
  have := hc v
  rw [Set.ncard_le_one (Set.toFinite _)] at this
  exact absurd (this 0 hv0 1 hv1) (by simp)

end ChenPrescribedParityMarker
