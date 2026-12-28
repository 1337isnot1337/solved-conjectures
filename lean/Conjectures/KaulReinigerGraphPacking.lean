import Conjectures.KaulReinigerGraphPacking.Connected
import Conjectures.KaulReinigerGraphPacking.LeafMain
import Conjectures.KaulReinigerGraphPacking.Instances

/-!
# Extremal pairs for the Kaul–Reiniger graph packing bounds

Formalization of `results/kaul-reiniger-graph-packing/`. A graph `H` packs with a graph `G` on
the same number of vertices when some bijection of the vertex sets takes edges of `H` to
non-edges of `G` (`Packs G H`).

* `degree_sum_classification`: the pairs with `S_{Δ(G)}(H) + S_d(G) ≤ n`, `H` `d`-degenerate,
  which do not pack; `packs_of_topSum_le`: there are none when `Δ(G), d ≥ 2`.
* `forest_classification`: the pairs with `H` a forest and `S_{Δ(G)}(H) + Δ(G) ≤ n` which do
  not pack.
* `leaf_bound_classification`: the pairs with `H` a forest and `3 Δ(G) + ℓ*(H) = n + 1` which
  do not pack.
* `extends_of_short_sums`, `packs_of_short_sums`, `exists_testSufficient_iff`,
  `connected_counterexample`: the truncation obstruction for degeneracy criteria.
-/
