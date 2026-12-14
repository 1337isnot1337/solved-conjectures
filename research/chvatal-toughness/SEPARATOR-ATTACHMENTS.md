# Distinct separator attachments and Hamilton stitching

14 December 2026. Structural theorem toward [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). It reduces Hamiltonicity to local spanning linkages when there is a suitable separator. It is not a resolution or an unconditional toughness threshold. Direct written self-audit; no independent review or priority claim.

## The separator allocation theorem

Let G be finite simple and t-tough, and let S be a vertex cut with components K_1 through K_m outside S. Reserve a subset R of S of size at most t. In each component i exclude a set F_i of internal vertices, and assign every other vertex v a positive integer endpoint capacity b(v). Specify an integer demand d_i at least one with these conditions:

- d_i+|F_i| is at most t.
- The total allowed internal capacity in K_i is at least d_i.
- The size of S minus R is at least the sum of the demands.

Then there are d_i actual edges from the allowed vertices of K_i to S minus R for each i, all using distinct separator vertices, and no internal vertex used more than its capacity. S need not be a clique or a minimal separator.

**Proof.** Make a network with a source-to-component arc of capacity d_i, arcs from each component to its allowed vertices with capacity b(v), original boundary edges oriented from these vertices to the nonreserved separator with capacity larger than the total demand, and unit capacity arcs from the nonreserved separator to the sink. Max-flow/min-cut, with integrality, reduces the desired statement to the following inequalities, one for every X contained in S minus R. Define s_i as the sum of capacities of allowed vertices in K_i adjacent to a nonreserved separator vertex outside X. Then the inequality is
```math
\lvert X\rvert \ge \sum_i (d_i-\min(d_i,s_i)).
```
Indeed, fixing the source-side separator vertices to be X costs |X|. Leaving the component node on the sink side costs d_i; putting it on the source side requires paying s_i for the exposed allowed endpoints, and all other internal vertices can stay on the source side. These choices are independent across components.

If no component has a deficit, the inequality holds. If X exhausts S minus R, the total-space hypothesis proves it. Otherwise let I be the nonempty set of deficient components with s_i<d_i. In G delete X, R, and, for each i in I, delete F_i and every allowed vertex counted in s_i. The latter deletions cost at most s_i vertices, because their capacities are positive integers. Some allowed vertex of every deficient component survives, since its total allowed capacity is at least d_i. All these survivors have no neighbor left in S and are separated from other original components. Since at least one separator vertex survives, the cut leaves at least |I|+1 components. Toughness gives
```math
\lvert X\rvert+\lvert R\rvert+\sum_{i\in I}(\lvert F_i\rvert+s_i)
\ge t(\lvert I\rvert+1).
```
Subtract the reserved allowance and the internal costs to obtain the displayed network inequality. This completes the proof.

For uniform demand d with no internal exclusions, the threshold d is sharp for the distinct-port allocation assertion. Join a clique S to m disjoint cliques of order at least d. The toughness is |S|/m, by removing S alone; any disconnecting cut removes all of S and leaves at most m components. For any t<d, |S|/m can be at least t but less than d for large m. Distinct allocation then fails for cardinality reasons. This is not a Hamiltonicity obstruction.

## Consequences for integral Hamiltonicity

Suppose G is 2-tough and there is an S for which each nonsingleton component of G-S is Hamilton-connected: any two distinct vertices of it are ends of a spanning path. Give these components demand two and unit internal capacities. For a singleton use capacity two at its only vertex. With no reservation or exclusions, the total-space condition follows from toughness applied to S. The chosen edges yield disjoint paths through all components, each having its two distinct ends in S, and all such terminal pairs disjoint. If S is a clique, concatenate these paths and the unused singleton vertices of S cyclically by edges of the clique. This is a Hamilton cycle.

A sufficient density condition in place of the clique is that the induced graph on S, after adding the m virtual terminal-pair edges, has degree sum at least |S|+m at every nonadjacent pair. In particular, minimum degree at least (|S|+m)/2 in G[S] suffices. The needed matching-preserving closure is elementary: add a missing edge xy and suppose the new graph has a Hamilton cycle containing all m virtual edges. If the cycle uses xy, delete it to get a Hamilton x-y path. Index each of its |S|-1 edges in path order. For more than m indices i, x is adjacent to the vertex after edge i and y to the vertex before edge i: the overlap is at least the degree sum minus (|S|-1). One such edge i is not virtual. Delete it and reconnect by those two chords, reversing one path segment; the resulting Hamilton cycle still uses every virtual edge. Starting with the completion to a clique and undoing missing edges one by one proves the assertion. Substituting the physical spanning paths for their virtual edges gives a single Hamilton cycle in G. The closure step is not a new matching theorem.

The allocation proof also gives Hamilton paths through a clique separator with prescribed ends in different components of G-S, or one in a component and one in S, when G is 2-tough and the same component hypothesis holds. An end in S is reserved. An end u in a nonsingleton component has demand one for that component and excludes u as the attachment endpoint; Hamilton-connectedness then gives a spanning path from u to the selected endpoint. An end at a singleton uses its own single attachment. All other components have demand two. The reserve and total-space bounds follow from |S|≥2m, and the demand-plus-exclusion bound remains at most two. The tails and intervening component paths concatenate in the clique. If both prescribed ends are in S, reserve both and use all original demands; this follows for 3-tough G because |S|≥3m≥2m+2. Both ends in the same outside component require a separate spanning two-linkage condition and are not covered.

## Scope and prior art

[Chvátal (1973)](https://doi.org/10.1016/0012-365X(73)90138-6) concerns all sufficiently tough graphs, with no prescribed separator. [Shan’s 2021 work on forbidden induced subgraphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p36/pdf/) also stitches clique components under stronger structural assumptions; it does not by its stated scope settle the present general cut-demand formula. [Chen–Fan–Liu](https://arxiv.org/abs/2612.05315) and [Chen–Tang](https://arxiv.org/abs/2612.16583) settle the stated forbidden-subgraph integral cases, and the latter also reports general fractional Hamiltonicity at toughness two. [Chiba–Tsugaki–Yamashita](https://doi.org/10.1016/j.disc.2023.113633) discuss prior degree-sum results for cycles containing matchings. The closure check above is included only to make the application explicit. Exact searches for tough clique separators, distinct endpoint matching and Hamilton-connected components found no matching general capacitated allocation statement with reserves and exclusions; the check is bounded, not priority certification.

The [replay](check_separator_attachments.py) compares the cut formula with recursive literal endpoint allocation, including forbidden endpoints, reserves, nonunit capacities and infeasible instances. It does not substitute for the proof. The missing Chvátal step is to force a tractable separator and adequate local spanning paths in every hypothetical high-toughness counterexample, or to overcome their absence.
