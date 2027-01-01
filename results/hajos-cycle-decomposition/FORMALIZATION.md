# Lean proof of the splice criterion

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude Sonnet 5.6 in [#3980](https://github.com/1337isnot1337/solved-conjectures/pull/3980). The mathematics is the [written proof](PROOF.md).

The [module](../../lean/Conjectures/HajosSplicing.lean) works with finite multigraphs given by a map from edges to ordered pairs of ends. A cycle is a nonempty connected edge set in which every degree is zero or two, so two parallel edges form a cycle. A path from `a` to `b` is an edge set which becomes a cycle when one edge from `a` to `b` is added. The weight is the order plus the number of surplus parallel edges.

It proves the following.

- `isCycle_substitute` starts with a loopless cycle and an injective map of vertices. Each edge becomes a nonempty path between the images of its ends. The paths are edge-disjoint, avoid other vertex images and have disjoint interiors. Their union is a cycle.
- `splice` is the splice criterion. From bounded decompositions of the apex graph and of the reduced `Y` side, edge-disjoint routes for the unmarked pairs, disjoint `X` paths inside each reduced cycle and the inequality on the weights, it decomposes the whole graph into at most ⌊(w(G) − 1)/2⌋ cycles.
- `weights_of_one_omission` shows that the weight inequality holds when exactly one pair is marked and the number of cut edges exceeds the number of distinct endpoints in `X` by at most one.
- `weight_glued` and `weight_apex` are the two weight identities.

## How the hypotheses are stated

The two bounded decompositions are hypotheses. The written proof obtains them from the assumption that every even multigraph of smaller weight meets the bound. The Lean theorem also takes the routes as given paths, names the two cut edges of each apex cycle through functions `first` and `second`, and requires distinct `Y` endpoints for each marked pair. The `Y` shore must be nonempty and both shores must be loopless. The number of cut edges need not be written as `2k`, since the decomposition of the apex graph already forces it to be even.

## Related Lean on the research branch

[TwoOmissions.lean](https://github.com/1337isnot1337/solved-conjectures/blob/0972242df8ece6e8e61479847f5f0091cf5dd20e/research/hajos-cycle-decomposition/TwoOmissions.lean) on the `research` branch checks the choice of two disjoint paths, the boundary pairing and the cycle count for the two-omission argument. It does not build cycle decompositions of a graph, and the module here does not reuse it.

## Not covered

- The induction itself: that the apex graph and the reduced side are even and have smaller weight.
- The corollary that every one-omission-pairable shore yields the routes.
- The max-flow certificates for hubs and global minimum cuts.
- The next-to-minimum cuts, the two-block obstruction and the two-apex repair.

The conjecture remains open.
