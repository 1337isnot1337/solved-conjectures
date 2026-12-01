# Edges between two disjoint paths

In a finite simple graph in which every cycle has fewer chords than vertices, let $P,Q$ be vertex-disjoint paths with $s$ vertices in total. Singletons count as paths. If $m$ edges join them, then
```math
m\le 6s+5.
```
The bound is independent of the relation between the two path lengths and needs no assumption on endpoint degrees. More precisely, for $m\ge2$ the mean distance between two edge endpoints along the two paths controls $m$.

## Ordered triples

Orient each path arbitrarily, and identify a joining edge with its two endpoint positions $(x,y)$. Order the joining edges by $x$, breaking ties by $y$. Order them a second time by $y$, breaking ties by $x$. Color a pair red if the two orders agree on it, blue otherwise.

A monochromatic triple has the same middle member in the two orders. Take its other two edges as anchors. The two closed path intervals between the respective endpoints, together with the anchors, form a simple cycle. If the anchors share an endpoint, one interval consists of one vertex and the other contains at least two. In either case the middle edge lies on the vertex set of this cycle and is a chord. Every monochromatic triple thus supplies a different pair consisting of unordered anchors and a chord. Ties in either coordinate cause no problem because the middle coordinate belongs to the closed interval.

For anchors $i,j$ the cycle has length $|x_i-x_j|+|y_i-y_j|+2$. Its chord budget is at most one less. Therefore the number $T$ of monochromatic triples satisfies
```math
T\le \binom m2 + \sum_{i\lt j} (|x_i-x_j|+|y_i-y_j|).
```

For the reverse estimate, give edge $i$ red degree $d_i$ in this two-coloring of the complete graph on the $m$ joining edges. Each nonmonochromatic triangle has two vertices incident with both colors. Goodman's elementary count gives
```math
T=\binom m3-\tfrac12\sum_i d_i(m-1-d_i)
 \ge \frac{m(m-1)(m-5)}{24}.
```
This proves the more precise claim that the average of the two distances added together, over unordered pairs of distinct joining edges, is at least $(m-17)/12$.

## Summing over path cuts

If a cut between two successive vertices of $P$ separates $u$ joining-edge endpoints from the other $m-u$, its contribution to the distance sum is $u(m-u)\le m^2/4$. The same calculation holds on $Q$. There are $s-2$ cuts in total. Hence
```math
(m-17)(m-1)\le 6m(s-2),\qquad
m^2-(6s+6)m+17\le0.
```
The latter inequality is impossible for $m\ge6s+6$. The cases $m=0,1$ are immediate.

## Consequence for a path partition

Partition an $n$-vertex graph into paths. For each part $P$, write $w_P$ for its order. Join two parts in a simple graph $J$ whenever an edge of the original graph runs between them. Combining the bound with the [single-path theorem](TRACEABLE.md), every admissible graph satisfies
```math
e(G)\le 6n-6|V(J)|+6\sum_{P\in V(J)}w_P d_J(P)+5|E(J)|.
```
The first term uses the single-path bound $6w_P-6$, also valid for a singleton. A prospective counterexample of unbounded average degree must make the vertex-weighted average interaction degree unbounded for every such partition: indeed $2|E(J)|\le\sum_P w_P d_J(P)$. High interaction degree alone gives no witness. A star partition can have one long path meeting many singletons at only one edge each.

[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121) · [Earlier cubic two-factor argument with a different target](WORKER22-SOURCE-CHECK.md)
