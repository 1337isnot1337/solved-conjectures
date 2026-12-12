# Repeated removal of full rows in a balanced coloring

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. [Issue 45](https://github.com/1337isnot1337/solved-conjectures/issues/45) · [continuation and source screen](https://github.com/1337isnot1337/solved-conjectures/issues/45#issuecomment-7650303411) · [related work](../sources-20261212.md).

This is a necessary condition toward [Erdős and Gyárfás, Conjecture 1, p. 80](https://users.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf#page=2). The argument rules out connectedness under a bound on the number of doubled incidences. It leaves the general problem open. Written argument, no independent review or Lean verification.

## Statement

Suppose $r\ge5$ and there are $r$ pairwise edge-disjoint simple graphs $G_1,\ldots,G_r$ on the same $r^2+1$ vertices, each of independence number at most $r$. Reduce **each** graph to an edge-minimal spanning subgraph with this property. Continue to use $G_i$ for these reduced graphs. Every edge deletion raises the independence number to $r+1$, so each graph has independence number $r$. A counterexample gives such a packing. Leftover edges can always be assigned arbitrarily to give a coloring, but we do all the counting in the packing.

Write $q_j$ for the number of components of $G_j$ that are complete graphs of order $r$. Set
```math
 L=\begin{cases}
 1 & 5\le r\le12,
 \\ \lceil r/9\rceil & r\ge13 .
 \end{cases}
```

Let $F$ be **any** clique of order $r$ in $G_i$. For $j\ne i$, let $t_j(F)$ count the vertices outside $F$ with two $G_j$-neighbors in $F$. Let $b_i(F)$ count the outside vertices with a $G_i$-neighbor in $F$. We prove
```math
 t_j(F)\ge r-q_j+L,\qquad
 \sum_{j\ne i}q_j\ge(r-1)L-1+b_i(F).
 \tag{1}
```
In particular, **every** other graph with $t_j(F)\le r$ is disconnected and has at least $L$ complete components of order $r$. At least one such $j$ exists for each $F$. Over the whole packing,
```math
 \sum_j q_j\ge rL-1 .
 \tag{2}
```
Components counted in different graphs intersect in exactly one vertex. The argument for $L=1$ works for every $r\ge5$ without using the large-deficit estimate below.

The distinction between a full row and a component matters. An edge-minimal graph can initially have a full row with edges to other rows. We show how to remove these rows repeatedly and charge one double each time, even after a row has acquired vertices from previous steps.

## The pivot argument with rows already removed

Every graph has clique number at most $r$, since a larger clique would be independent in a different graph. If $Q$ is an $r$-clique in one graph, every outside vertex has at least one neighbor on $Q$ in **each** other graph. Thus in the graph of $Q$ it has at most one such neighbor. In particular between disjoint $r$-cliques of that same graph the edges form a matching.

Fix $F$ and $j$ as in (1) and work in $H=G_j$. Index the vertices of $F$ as pivots. They are independent in $H$. The support of any vertex is the set of pivots in its closed $H$-neighborhood. Each support has size one or two. Call a two-element support vertex a double.

Keep some pivots active and restrict each remaining vertex's support to them. Each active pivot has a row consisting of all vertices whose restricted support is that pivot alone. The operation is to remove a row of size $r$ together with its pivot, then restrict all remaining supports again. No remaining support becomes empty, since every vertex which would lose its last pivot belonged to the removed row. An active pivot has no neighbor in any previously removed row. A vertex of such a row had no other active pivot in its support at the time of removal.

Suppose $q$ disjoint cliques of order $r$ have been removed by this procedure. There are $s=r-q$ active pivots and a remainder $R$ of order $sr+1$. Two facts allow the iteration.

1. **An independent $(s+1)$-set in $R$ cannot contain an active pivot.** If $q=0$ this is the independence bound. Otherwise such a set would leave at least $r-s=q$ choices in each removed clique, since the pivot forbids none there. Choose one vertex in each clique greedily. Each earlier choice forbids at most one vertex in the next clique. This gives $r+1$ independent vertices.
2. **If $s\ge2$, all current rows are cliques.** Two nonadjacent members of one row, together with the other $s-1$ active pivots, would violate fact 1. This includes vertices that started as doubles.

### Why an iteration cannot end with just one pivot

Suppose $S$ is independent of size $s+1$ in $R$ and $q\ge2$. Each of the $q$ cliques has at least $q-1$ vertices avoiding $S$. For every removed pivot **except possibly the first**, its earlier removal order forces a neighbor in $S$. Indeed if that pivot avoided $S$, choose it first. It has no neighbor in the first removed clique. Choose from the other $q-2$ cliques greedily and leave the first removed clique to the end. At each step at most $q-2$ earlier choices can forbid vertices there. This again gives $r+1$ independent vertices.

Every member of $S$ still has an active support, hence at most one removed pivot in its original support. Consequently
```math
 q-1\le s+1 .
 \tag{3}
```
If $s\ge2$ and equality holds, every member of $S$ has exactly one active pivot. They would lie in $s$ clique rows, which is impossible. So $q-1\le s$ in that case.

At $s=1$ there must be such an $S$, since $R$ has $r+1$ vertices and cannot be complete. But $q-1=r-2>2$. This proves that we never reach $s=1$.

### Which rows cost a double

In an edge-minimal graph, every vertex of an $r$-clique $Q$ that is not a component has an outside neighbor. To see this, take a cross edge $uv$ with $u\in Q$ and an independent $(r+1)$-set after deleting it. This set contains $u,v$ and no other point of $Q$. Replacing $u$ by a member of $Q$ with no outside neighbor would contradict the independence bound before deletion.

The removed pivot sees no earlier row. Its outside neighbor, if required, is therefore still present. That neighbor is a double with both supports active just before the removal, and becomes a singleton. Each of the $q$ removals thus consumes at least one distinct double, except when removing a clique component. If $t'$ counts the surviving doubles, we have
```math
 t_j(F)\ge t'+q-q_j .
 \tag{4}
```

## The stopping configuration

Stop when no row has size $r$. This happens with $s\ge2$ by the preceding argument. The row deficits $d_a=r-|C_a|$ for the active rows $C_a$ are positive and
```math
 t'=1+\sum_a d_a .
 \tag{5}
```
Already (4) and (5) imply (1) with $L=1$. If $s\le3$ and $r\ge13$ then $q\ge10$, so (3) rules out **every** independent $(s+1)$-set in $R$. For larger $s$ we retain fact 1.

For the larger value of $L$, use the proof of [Larmer, Sections 1–6, equations (3)–(12)](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/eight.md). Here are the changes needed to check the hypotheses when the number of pivots differs from $r$.

* The nonedge bound in $H$ on every $U$ is still $(r-1)(|U|-r)$. Each other graph needs at least $|U|-r$ edges, by deleting one endpoint per edge. Thus all the two-row edge and one-row capacity estimates use the original $r$.
* For a double, its missed sets in its two rows are completely joined. A contrary pair would extend it and the other $s-2$ pivots to $s+1$ independent vertices. For the sole-label test in Section 2 of that proof, two nonadjacent points of the same sole label need replacements in at most two other rows. Choosing one replacement in each such row as in that proof uses at most three indices altogether. For $s\ge4$ both extensions leave an active pivot, contradicting fact 1. For $s\le3$ no extension is possible by (3). The three exceptional numerical orders in the cited proof use only the weaker sole-label conclusion established there.
* Every remaining point gets a label under the small-deficit assumption by the same product bound. In equation (8) replace $r^2$ by $sr$. The left side is now $(r-1)(\sum_a |U_a|-sr)$, where $U_a$ is the set of points receiving label $a$. Counting labels on the $sr+1$ remaining points gives exactly the same constant term $r-1$ and the same excess for multiple labels. The per-label inequalities and numerical estimates are unchanged. They do not bound the total number of doubles or require $r$ distinct rows.

This gives $\max_a d_a\ge\lceil r/9\rceil$. I checked the argument and replayed [the accompanying exact arithmetic](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/audit_eight.py) with Python 3.12. All 987 orders from 13 through 999 and the rational inequalities from 1,000 onward passed. The source SHA-256 is `23b50bed08adde71502046ddfa419f5e1f2ccc8ccffb685ad31c9360388e9e9c`. This use of the large-deficit argument is a dependency on a research draft.

Hence $t'\ge1+(s-1)+L=s+L$. Equation (4) gives the first inequality of (1).

## Counting across colors

At most one graph can double at an outside vertex, and none can double if it sees $F$ in $G_i$. Therefore
```math
 \sum_{j\ne i} t_j(F)\le r(r-1)+1-b_i(F) .
```
This gives the second inequality in (1) and guarantees some $t_j(F)\le r$.

There is a first $F$ to which we can apply the argument. A graph with at most the mean edge count has average degree at most $r$. If its clique number were at most $r-1$, [Abiad, Kumar and Pragada, Theorem 3.1](https://arxiv.org/abs/2609.00210) and Cauchy–Schwarz would give independence number at least $(r^2+1)/r>r$. This step is the same as in [the earlier cutoff proof](../cutoff.md).

Thus some $q_j$ is positive. Now take $i$ with $q_i$ largest and $F$ one of its complete components. If $Q=\sum_j q_j$ then
```math
 (1-1/r)Q\ge Q-q_i\ge (r-1)L-1 .
```
Integrality yields (2). For different colors, two complete components of order $r$ must meet. Otherwise a member of one component could be added to the other as an independent set in the first color. They share at most one point by edge-disjointness.

## What remains

[The earlier absorption argument, Appendix D](https://erdosproblems.ai/wiki/research/erdos_617/independent/small_independence_and_packing_obstructions) treats a first round and points out the problem with iterating it. Fact 1 and the ordered choice leading to (3) address that problem. The [critical clique argument](../critical-clique-attachments.md) already supplies the exterior-neighbor property. [Cameron Lyons's packing results](https://github.com/Cameron-Lyons/formal-math-lab/blob/38106d72c9812c4edcfb8de714539c71d40d2506/erdos/617-missing-colors/Erdos617/SparseFullPacking.lean) force many full rows meeting in transversals. Here the count in (2) is for actual components of the simultaneous edge-minimal packing.

A removed component consumes no double. This is the precise gap in continuing the iteration from $t_j(F)\le r$. After all complete components of order $r$ in one color are set aside, that color has a remainder with $ar+1$ vertices and independence number $a=r-q_j$. The other colors must function on all those remainders at once. I have not ruled this out.
