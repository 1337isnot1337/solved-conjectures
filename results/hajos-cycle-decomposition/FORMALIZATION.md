# Lean proof of the splice criterion

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude. The mathematics is the [written proof](PROOF.md).

The [module](../../lean/Conjectures/HajosSplicing.lean) works with finite multigraphs given by a map from edges to ordered pairs of ends. A cycle is a nonempty connected edge set in which every degree is zero or two, so two parallel edges form a cycle. A path from `a` to `b` is an edge set which becomes a cycle when one edge from `a` to `b` is added. The weight is the order plus the number of surplus parallel edges.

It proves the following.

- `isCycle_substitute` replaces every edge of a cycle by a path, with the paths meeting only at images of vertices of the cycle, and obtains a cycle.
- `splice` is the splice criterion. From bounded decompositions of the apex graph and of the reduced `Y` side, edge-disjoint routes for the unmarked pairs, disjoint `X` paths inside each reduced cycle and the inequality on the weights, it builds a decomposition of the whole graph into at most floor of half of one less than its weight cycles.
- `weights_of_one_omission` shows that the weight inequality holds when exactly one pair is marked and at most one `X` end is repeated.
- `weight_glued` and `weight_apex` are the two weight identities.

## How the hypotheses are stated

The two bounded decompositions are hypotheses. The written proof obtains them from the assumption that every even multigraph of smaller weight meets the bound. The Lean theorem also takes the routes as given paths, names the two cut edges of each apex cycle through functions `first` and `second`, and asks that the `Y` shore be nonempty and that neither shore have loops. The number of cut edges need not be written as `2k`, since the decomposition of the apex graph already forces it to be even.

## Related Lean on the research branch

[TwoOmissions.lean](https://github.com/1337isnot1337/solved-conjectures/blob/0972242df/research/hajos-cycle-decomposition/TwoOmissions.lean) on the `research` branch checks the choice of two disjoint paths, the boundary pairing and the cycle count for the two-omission argument. It does not build cycle decompositions of a graph, and the module here does not reuse it.

## Not covered

- The induction itself: that the apex graph and the reduced side are even and have smaller weight.
- The corollary that every one-omission-pairable shore yields the routes.
- The max-flow certificates for hubs and global minimum cuts.
- The next-to-minimum cuts, the two-block obstruction and the two-apex repair.

The conjecture remains open.
