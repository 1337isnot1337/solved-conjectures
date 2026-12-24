# Overlapping target sets in majority three-coloring

**Partial result for [#1762](https://github.com/1337isnot1337/solved-conjectures/issues/1762).** The [disjoint-block count](TARGET-BLOCKS.md) uses disjoint target sets. The following argument permits each vertex to belong to **up to two** sets. It gives a weaker exponential count and a precoloring extension.

Let a finite loopless digraph have 73 distinct out-neighbors at each vertex, with opposite arcs permitted. Let $\mathcal B$ be a family of 73-element subsets of the vertices, with each vertex in at most two of them. Suppose each vertex has at least 62 out-neighbors in one member of $\mathcal B$, which can depend on the vertex. Give each vertex an arbitrary list of three distinct colors.

**Claim.** Any prescribed list choices on a set $F$ meeting each block in at most three points, with pairwise distinct prescribed colors within each block, extend to a majority coloring. In particular there are at least $6^{n/111}$ majority choices on $n$ vertices. There is no indegree restriction.

### Proof

We impose a cap of 25 uses of each color in each block. This suffices because at most $73-62=11$ out-neighbors are outside a vertex's target, and $25+11=36$.

First fix the choices on $F$. Represent each block by a vertex of an auxiliary multigraph. Each uncolored point belonging to two blocks gives an edge joining them. For a point in one block use an edge from that block to a fresh leaf. For a point in no block take a separate edge with two fresh endpoints. The auxiliary multigraph is loopless and parallel edges are possible. Each edge carries the original three-element list.

Orient the edges so that indegree and outdegree differ by at most one at each vertex. For example, in each component pair the odd-degree vertices, add an edge for each pair, orient an Euler tour and delete the added edges. Separate every vertex into a tail copy and a head copy. Split each copy further into groups of at most three incidences, using as few groups as possible. The resulting multigraph is bipartite with maximum degree at most three.

By [Galvin's theorem on list edge coloring of bipartite multigraphs](https://www.sciencedirect.com/science/article/pii/S0095895685710118), choose a color from each edge list so each group sees each color at most once. If a block has one, two or three prescribed points, the remaining degree is at most 72. Each of the two copies has degree at most 36. Thus a color occurs at most $12+12+1=25$ times, including at most one fixed occurrence. At a block without a prescribed point the degrees are 36 and 37, giving $12+13=25$. Reading back the edge colors proves extension.

### Counting extensions

Start with no fixed points and repeat the balanced orientation and separation into tail and head copies, **without** splitting into triples. The bipartite multigraph now has maximum degree at most 37. Using Galvin's theorem with a common list of 37 labels, partition the edges into 37 matchings. A largest matching gives a set $F$ of at least $n/37$ points meeting each original block at most twice, once per copy.

Join points of this $F$ when they share a block. The resulting simple graph has maximum degree two. Proper list choices on it are eligible for extension. A path on $m$ vertices, including an isolated vertex, has at least $3\cdot 2^{m-1}$ choices. A cycle with identical lists has $2^m+2(-1)^m$ choices by the usual cycle coloring formula (the trace of the power with exponent $m$ of the off-diagonal all-ones matrix of order three, with eigenvalues $2,-1,-1$). Otherwise order the cycle so that the first list has a color missing from the last. Starting with this color gives at least $2^{m-1}$ choices, and each of the two other starts gives at least $2^{m-2}$ by leaving at least one choice at the last vertex.

In all cases there are at least $6^{m/3}$ choices per component. Indeed $2^m-2\ge(3/4)2^m\ge 6^{m/3}$ for $m\ge3$. Distinct prescriptions have disjoint sets of extensions. Multiplying gives the claimed count.

### Why the full partition test misses some of these graphs

Take a $73\times73$ grid with rows and columns as the blocks. Indices are residues modulo 73. A cell $(i,j)$ off the diagonal targets row $i+1$. A diagonal cell $(i,i)$ targets column $i+1$. First send each cell to its entire target. This is loopless and 73-regular. Every line is used as a target. One may redirect up to 11 arcs at each vertex to arbitrary distinct new destinations outside the original line, avoiding loops. The diagonal is an eligible $F$ of size 73 for any list choices there.

Suppose a partition passed the general test in the merged note, with caps $c_B\ge\lceil|B|/3\rceil$. For a set $X$ define its savings as

```math
S(X)=\sum_B (|X\cap B|-c_B)_+.
```

At a vertex $v$ the closed neighborhood $H_v$ has size 74. The test requires at most 37 after capping, so $S(H_v)\ge37$. Adding one point increases savings by at most one. For the target line $L$ there are at most 12 members of $H_v$ outside $L$, including $v$. Consequently $S(L)\ge25$ for each of the 146 lines.

For any one part of size $s$ with cap $c$, call a line heavy if it meets that part in more than $c$ points. If there are $h$ heavy lines, the sum of their incidences with the part is at most $2s$. It is also at most $s+\lfloor h^2/4\rfloor$, since a point counted twice must be the intersection of a heavy row and a heavy column. The part contributes at most

```math
\min(2s,s+\lfloor h^2/4\rfloor)-hc
```

to the sum of line savings when $h>0$. This is at most $2s/3$. For $h=1$ use $s-c$, for $h=2$ use $s+1-2c\le s-c$, and for $h=3$ use $s+2-3c\le2$ with $s\ge3$. For $h\ge4$ use $2s-4c$. With no heavy lines the contribution is zero.

Thus the sum of line savings is at most $\lfloor2\cdot5329/3\rfloor=3552$, contradicting $146\cdot25=3650$. This separates the two sufficient conditions even at 62 hits. It does not exclude other coloring methods.

### Scope and checks

The general [majority three-coloring conjecture](https://arxiv.org/abs/1608.03040) remains open here. The overlap argument does not preserve the larger bases for disjoint targets in [#2802](https://github.com/1337isnot1337/solved-conjectures/pull/2802).

Run `python3 research/majority-three-coloring/check_overlapping_targets.py` from the root. The [checker](check_overlapping_targets.py) tests the caps, small list cycles, both grid constructions and the savings bound. These are checks of a written proof. No Lean verification or priority claim is made.
