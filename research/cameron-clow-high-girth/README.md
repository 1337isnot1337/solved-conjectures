# High ordinary girth and chromatic path spans

**Research for [#1780](https://github.com/1337isnot1337/solved-conjectures/issues/1780), 12 December 2026.** For a finite simple graph $G$, let $r_t(G)$ be the maximum chromatic number induced by the vertices of at most $t$ simple paths. Singletons count as paths and paths may intersect. Put $r=r_1$.

[Cameron and Clow, Conjecture 7.5, p. 29](https://arxiv.org/pdf/2506.19100v1#page=29) ask whether there is a cyclic graph $H$ for which $\chi$ is bounded by a function of $r$ on graphs excluding $H$ as an induced subgraph. It would suffice for a disproof to give, for every $g$, graphs of girth greater than $g$ and unbounded chromatic number with $r$ bounded in terms of $g$. Indeed we could take $g$ equal to the length of a cycle in $H$.

The [earlier lift](../erdos-hajnal-odd-cycle-chromatic-span/HIGH-GIRTH-EDGE-LIFT.md) gives arbitrary girth at $\chi=4$ and $r=3$. [Phal and Gemini](https://github.com/shubhamphal/erdos-640/blob/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex#L162-L184) give arbitrary **odd** girth, arbitrary chromatic number and $r_t=3$ for every prescribed $t$. This settles the [unrestricted problem](https://github.com/1337isnot1337/solved-conjectures/issues/1010#issuecomment-7649341812) externally and excludes every nonbipartite choice of $H$ here. The distinction already matters for a four-cycle.

**Update.** The [nested extension theorem](TOWERS.md) gives a uniform six-color bound for all four-cycle-free subgraphs of the Phal–Gemini family. It also bounds the chromatic number after excluding any fixed complete bipartite subgraph. This strengthens the local obstruction below for these hosts.

## A bound for unions of paths

If $t,d$ are positive integers and $`|V(G)|\lt (t+1)^d`$, then

```math
\chi(G)\le d\,r_t(G).
```

For $t=1$ this is the logarithmic bound of [Phal and Gemini](https://github.com/shubhamphal/erdos-640/blob/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex#L1011-L1022). The dependence on $t$ matters when choosing a copy for a deep vertex of a tree.

For $d=1$ use singletons. For $d\ge2$, run a depth-first search in each component. Call a vertex heavy if the subtree rooted there, including that vertex, has size at least $`(t+1)^{d-1}`$. The bottommost heavy vertices have pairwise disjoint subtrees. There are at most $t$ of them, and the heavy set is the union of their paths to the roots. Give it $r_t(G)$ colors.

Every graph edge has comparable endpoints in the search forest. Indeed if the earlier discovered endpoint had finished before the other was discovered, its search would have visited that other endpoint. The remaining graph separates into subtrees of size less than $`(t+1)^{d-1}`$, without edges between them. The path-union bound passes to induced subgraphs, so induction uses a common disjoint palette of $`(d-1)r_t(G)`$ colors for these subtrees.

## What a four-cycle forbids

At each internal node $v$ of a finite rooted tree place a graph $G_v$, with the children of $v$ indexed by its vertices. All copies are disjoint. A branch from the root through $v$ specifies a vertex of every copy strictly above $v$, according to the next child taken. At a leaf we may put new vertices and join each to a subset of the specified vertices along its branch. Call the new vertices caps. They form an independent set. There are no further edges between the parts.

This is the incidence pattern of [the tree of copies in the odd-girth construction](https://github.com/shubhamphal/erdos-640/blob/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex#L779-L807). We allow deletion of any cap incidences. Require the resulting graph to contain no ordinary four-cycle.

At a node $v$ with $s$ strict ancestors, mark a vertex $x$ of $G_v$ if some cap sees $x$ and at least two specified vertices strictly above $v$. Denote this set by $D_v$. **Regardless of how many descendants $v$ has**,

```math
|D_v|\le\binom{s}{2}.
```

Indeed a cap specifying $x$ has no other neighbor in $G_v$, and two caps cannot use the same pair of the $s$ earlier vertices. Such a pair and the two caps would form a four-cycle. Every cap therefore has at most two neighbors outside the union of the marked sets, namely its first two neighbors along its branch when it has at least two.

If $`t\ge\max(1,s)`$ and $`r_t(G_v)\le b`$, the path-union bound gives $`\chi(G_v[D_v])\le 2b`$. A copy with $`\chi(G_v)\gt 2b`$ always has an unmarked choice. This applies also to a subgraph retaining that much chromatic number, since $r_t$ cannot increase under taking subgraphs.

### An obstruction to using augmented trees directly

Suppose every internal node has these path-union and chromatic hypotheses, with $t$ allowed to depend on the node. One cannot place a cap with at least three neighbors at **every** leaf of a nontrivial tree while avoiding four-cycles.

Take a deepest internal node $v$. A cap at any of its children sees at most one vertex of $G_v$. Thus a cap of degree at least three uses a pair of the same $s$ earlier vertices, even if it omits the last choice. Distinct children require distinct pairs, so the number of children is at most $`\binom{s}{2}`$. But the path-union bound forces $`|V(G_v)|\ge(t+1)^2`$.

[Alon, Kostochka, Reiniger, West and Zhu, Theorem 1.3](https://arxiv.org/pdf/1412.8002v2#page=2) allow any fixed arity for a large-girth augmented tree. The required height can exceed a path budget chosen from that arity. Even varying the arity with depth cannot meet all the hypotheses above. The obstruction concerns the requirement at every leaf. It leaves open selective placements and other constructions.

### Coloring after deleting the marked vertices

If every copy with its marked set removed has a proper coloring with $q\ge3$ colors, so does the entire graph with those sets removed. Use the same $q$ colors on every remaining copy. Each cap has at most two colored neighbors. Under the preceding path-union hypotheses the whole graph therefore has chromatic number at most $`q+2b`$ by coloring the marked sets with a separate common palette. Using a fresh palette at every level of a recursive construction gives no uniform bound.

## A path through the whole boundary of a copy

A second construction uses a finite hypergraph on a set $U$, with every edge of size $n\ge2$. For every edge $e$, take a separate connected graph $F_e$ on $n$ vertices and add a perfect matching between it and $e$. Keep $U$ independent. Use no other edges. For the construction and its history see [Kostochka and Nešetřil, §1](https://kostochk.web.illinois.edu/docs/2000/cpc1999Nes.pdf#page=1). If every $F_e$ has chromatic number $m$ and the hypergraph has no coloring with $m$ colors avoiding monochromatic edges, the graph has chromatic number $m+1$. In fact a monochromatic edge would remove one color from its entire copy, and an extra color on $U$ always suffices.

If the copies have girth at least $g$ and the incidence graph has girth at least $g$, so does the construction. A cycle using a matching edge projects, after contracting the copies, to a nonempty closed trail in the incidence graph. Every incidence corresponds to just one matching edge. That trail contains a cycle of length at most its own.

**Boundary lemma.** Call an edge $e$ exposed if some simple path entirely outside $F_e$ contains every vertex of $e$. The unexposed hyperedges are weakly two-colorable. Consequently, if the entire hypergraph needs $q$ colors, the exposed edges on their own need at least $\lceil q/2\rceil$. In particular there is an exposed copy whenever the construction above is used with $m\ge2$.

Run a depth-first search on the incidence graph, starting each tree on the $U$ side. Assign a binary color to each vertex of $U$ by taking **half** its depth modulo two. Every nonleaf hyperedge node has a parent and a child on the $U$ side. Their depths differ by two, so such an edge is bichromatic.

For each leaf hyperedge $e$, every neighbor is on its root path by comparability of endpoints. Delete the last node $e$ of that path. Every internal hyperedge node $f$ of the remaining path is between two vertices of $U$. Replace this step by the two matching edges and a simple path inside $F_f$ between their matched ends. The resulting path is simple because the copies are disjoint and no incidence node is visited twice. This proves exposure for every leaf. Thus the binary coloring works on all unexposed edges. Pairing this coloring with an optimal weak coloring of the exposed edges proves the quantitative assertion.

There is even a choice of the exposing path that separates any two points of $e$ by at least $g-2$ edges if the incidence girth is at least $g$. The intervening incidence segment closes to a cycle by going through $e$, and the replacement only increases length.

This prevents an argument that bounds path intersections with every attachment set just by taking a hypergraph of very large girth. A path passing all the attachment vertices outside a copy need not visit many vertices inside it. The problem of using multiple visits to that copy remains.

These arguments are written partial results. They do not settle Conjecture 7.5. Author checks only, no independent review or Lean verification.
