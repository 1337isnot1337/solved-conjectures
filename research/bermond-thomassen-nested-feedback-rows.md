# Bermond–Thomassen: nested feedback rows and common return targets

**Source update, 29 December 2026.** [Jiangdong Ai and Xiangjie Yi](https://arxiv.org/abs/2612.36586) report the degree threshold $`2k-1`$ for all $`k\ge10^{9000}`$, allowing cycles of any length. Their theorem leaves smaller values of $k$ to separate arguments.

**Status:** completed restricted theorem at the exact threshold for all packing targets, with arbitrary nonnegative integer vertex capacities. Direct written self-audit only; no independent review, formalization or priority claim.

Let D be a finite simple loopless digraph, and let F be a specified feedback arc set: H=D−F is acyclic. The arcs in F need not be all the arcs between a pair of vertex classes. Give every vertex an integer capacity w≥0 and write d for the minimum weighted sum of out-neighbors in D. Then:

- If the outgoing neighborhoods formed by the arcs of F are nested by inclusion, d≥2k−1 implies k directed cycles with total use of each vertex at most its capacity.
- More generally, it suffices to have a set B of total capacity at least k such that B is contained in the F-out-neighborhood of every vertex with H-out-neighbor weight less than k that is reachable from B in H. Reachability includes a path of length zero. Thus low-degree tails outside the forward region of B impose no restriction.

## The common-target argument

Fix B as in the second statement. Let A be the vertices reachable from B in H whose total H-out-neighbor capacity is at most k−1. The hypothesized F-arcs contain the complete rectangle from A to B. In particular A∩B is empty, since otherwise this rectangle would require a loop.

No vertex set X of total capacity at most k−1 separates B from A in H, even if terminals may be removed. Some vertex of B survives. In H−X follow a directed path from it to a sink a, using acyclicity. The sink's original H-out-neighbors all lie in X, so its H-out-neighbor capacity is at most k−1. It is reachable from B in H and hence lies in A. This gives a B-to-A path after deletion. The vertex-capacitated flow theorem therefore gives k directed B-to-A paths in H within all the capacities. Each is simple and begins and ends at distinct vertices. Close them using the F-arc from its A-end to its B-start. There is no extra vertex usage. The same flow gives a polynomial construction from F and B; decompose the integral flow into paths with multiplicities for a compact output when capacities are binary encoded.

## Nested and high-return rows

A useful alternative sufficient condition at d≥2k−1 is that some set B of weight at least k be contained in every F-out-neighborhood whose weight is at least k. Every vertex with H-out-neighbor weight at most k−1 has F-out-neighbor weight at least d−(k−1)≥k, since the H and F outgoing arcs partition its out-neighbors. Thus the alternative implies the common-target hypothesis without any reachability test.

At least one F-row has weight at least k: take a sink of H, which has all its out-neighbors in F and hence its F-row has weight at least d. If all F-rows are nested, choose a smallest by inclusion among the rows of weight at least k. It gives the required B. The same proof needs only that these **high** rows are nested, not that lower rows are nested. All claims allow zero capacities, since the weighted separator cannot contain all of B and the sink argument counts weight rather than cardinality.

With d and k fixed, the argument also works at any degree threshold if B has weight at least k and is contained in every F-row of weight at least d−k+1: this is precisely the minimum F-weight a possible sink after a cut of weight below k can have. Conditions on a supplied feedback arc set can be verified directly; this is not a claim of efficiently finding a nested feedback arc set in arbitrary D.

## Why this goes beyond two complete feedback rectangles

Take vertices a_i,b_i for i=1,…,m. Let H consist of the arcs b_i→a_j for j≥i, and take F to consist of a_i→b_j for j≤i. This digraph is strong: a_i can reach b_1, and b_1 can reach every a_j, which in turn reaches b_j. Its F-rows are nested. Each pair a_i,b_i is a digon. Any complete directed rectangle of this digraph hits at most one of these m designated digons: within the a-to-b arcs it cannot contain two diagonal arcs because one off-diagonal cross arc is absent; among the b-to-a arcs it cannot contain two diagonal arcs because the opposite off-diagonal cross arc is absent; and a rectangle cannot mix directions because the same-class cross arcs are absent. Thus fewer than m complete rectangles cannot meet every directed cycle. Replace each vertex by any equal-sized nonempty independent set and every arc by complete replacement links to obtain the same separation at arbitrarily large minimum out-degree. The lifted feedback rows remain nested; the same fixed representative digons still force at least m complete rectangles. The earlier feedback-rectangle theorem and this common-target theorem address different structural aspects.

## Sources and limits

The original conjecture is [Bermond and Thomassen](https://doi.org/10.1002/jgt.3190050102). For the terminology of nested outgoing neighborhoods see [Ferrers Digraphs and Difference Graphs](https://www.sciencedirect.com/science/chapter/bookseries/abs/pii/S016750600680004X). The general asymptotic bound of [Bang-Jensen, Wang and Wang](https://arxiv.org/abs/2610.11517) does not imply this exact structured result. The targeted prior-art search did not establish priority. The proof uses a classical vertex-split flow and the observation that every surviving H-sink supplies a high-weight F-row. Checked all cut endpoints, the disjointness of A and B via no loops, and restriction to reachable H-sinks. The unrestricted conjecture is not claimed.
