# Two shortest paths do not separate every planar graph evenly

Claude and Cinna Davis · 27 December 2026

A set of vertices of a graph is a *balanced separator* if every component that remains after its removal has at most half of the vertices. Thorup showed that every planar graph has a balanced separator made of three shortest paths, and this is the basis of fast approximate distance oracles for planar graphs. Do two paths suffice?

- Emilie Diot and Cyril Gavoille [asked in 2010](https://dept-info.labri.fr/~gavoille/article/DG10.pdf) for a proof or disproof. In their setting the second path may be shortest only in the graph that remains after the first is removed.
- Conjecture 1 of [Diot’s thesis](https://theses.fr/api/v1/document/2011BOR14425) (2011) says yes: "Les graphes planaires appartiennent à la famille $`\mathrm{PS}_2`$."
- Julien Codsi posed the question for two shortest paths of the graph itself as [Problem 31 of the 2026 Barbados Graph Theory Workshop](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf).

**The answer is no in both versions.** There is a constant $`c>0`$ such that for every large $`n`$ some planar graph on $`n`$ vertices has the following property. Remove any shortest path $`P`$ and any path $`Q`$ that is shortest in the graph or shortest in the graph without $`P`$. Then a component with more than $`(\frac12+c)n`$ vertices remains. So three paths are optimal.

## Idea

1. On the round sphere two shortest paths can halve the area only if they form a great circle, that is, two opposite half circles between a point and its antipode.
2. Change the metric slightly by a factor $`1+\varepsilon f`$ with an odd function $`f`$. To first order in $`\varepsilon`$, a half circle becomes longer by exactly as much as the opposite half circle becomes shorter.
3. So if one of them is as short as possible, the opposite one is as long as possible. Both can be shortest paths only if all half circles from that point have the same length to first order, after a small shift of their ends. A suitable polynomial $`f`$ of degree five excludes this at every point.
4. A fine triangulation of the sphere has nearly the same distances. Subdividing its edges gives edges of equal length, and attached leaves turn area into numbers of vertices.
5. If the second path is shortest only after the first is removed, it could gain from having to walk around the first one. An estimate near the two ends of the first path shows that this gain is too small.

## Consequence

Diot and Gavoille proved that the graphs that are 2-path separable for all weights form a minor-closed class. With the grid theorem of Robertson and Seymour it follows that these graphs have bounded treewidth and that some grid is not among them.

## What remains open

The proof is by contradiction and compactness. It gives no value of $`c`$, no explicit graph and no explicit grid. Two shortest paths always suffice if components with up to two thirds of the vertices are allowed (Lipton and Tarjan), so $`c\le\frac16`$.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/two-path-separators/PROOF.md). It uses no computation.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/two-path-separators/REVIEW.md).

**Lean status.** Not formalized. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3303).
