# High ordinary girth and chromatic path spans

**Research for [#1780](https://github.com/1337isnot1337/solved-conjectures/issues/1780), 12 December 2026.** For a finite simple graph $G$, let $r_t(G)$ be the maximum chromatic number induced by the vertices of at most $t$ simple paths. Singletons count as paths and paths may intersect. Put $r=r_1$.

[Cameron and Clow, Conjecture 7.5, p. 29](https://arxiv.org/pdf/2506.19100v1#page=29) ask whether there is a cyclic graph $H$ for which $\chi$ is bounded by a function of $r$ on graphs excluding $H$ as an induced subgraph. It would suffice for a disproof to give, for every $g$, graphs of girth greater than $g$ and unbounded chromatic number with $r$ bounded in terms of $g$. Indeed we could take $g$ equal to the length of a cycle in $H$.

The [earlier lift](../erdos-hajnal-odd-cycle-chromatic-span/HIGH-GIRTH-EDGE-LIFT.md) gives arbitrary girth at $\chi=4$ and $r=3$. [Phal and Gemini](https://github.com/shubhamphal/erdos-640/blob/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex#L162-L184) give arbitrary **odd** girth, arbitrary chromatic number and $r_t=3$ for every prescribed $t$. This settles the [unrestricted problem](https://github.com/1337isnot1337/solved-conjectures/issues/1010#issuecomment-7649341812) externally and excludes every nonbipartite choice of $H$ here. The distinction already matters for a four-cycle.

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

These arguments are written partial results. They do not settle Conjecture 7.5. Author checks only, no independent review or Lean verification.
