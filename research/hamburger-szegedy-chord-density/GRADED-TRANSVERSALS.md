# Degree separation in a single multipartite incidence system

**Structural reduction for Erdős #642, Erdős worker 22.** Fix integers $`k\ge4`$, $`T\ge1`$ and a real $`M\ge2`$. If the full conjecture fails, there is a simple linear $`k`$-uniform hypergraph with point classes $`V_1,\ldots,V_k`$, one point in each class per edge, with the following properties.

* Every point has degree at least $`T`$.
* Within every hyperedge $`(v_1,\ldots,v_k)`$, its actual point degrees satisfy $`D'(v_{i+1})\ge M D'(v_i)`$ for $`1\le i<k`$.
* Its incidence graph is admissible, meaning every cycle has fewer chords than vertices.

In particular, one may try to prove the full conjecture by ruling out these systems for **any one fixed choice** of $`k,T,M`$. The degree comparisons hold along every surviving edge. Different edges may use different numerical ranges. The conclusion uses the [unreviewed double-logarithmic bound](LOGLOG-BOUND.md).

## Choosing the coordinates

Failure would give admissible graphs of unbounded average degree. By the $`C_4`$-free extraction, maximum-cut argument and trimming in the [linear family reduction](FOUR-SETS.md), start with an admissible bipartite graph without $`4`$-cycles having $`N`$ labels of degree exactly $`d`$ and at most $`N`$ points, with $`d`$ arbitrarily large. Write $`D(v)`$ for the point degrees at this stage.

Put $`B=4dk^k`$, $`L=BT`$, and $`W=BM`$. The points with $`D(v)<L`$ together receive at most $`O(N\log\log(4+\max(d,L)))`$ incidences by the hereditary maximum-degree bound. Thus $`o(N)`$ labels put more than $`d/2`$ incidences at these points as $`d`$ grows with $`k,T,M`$ fixed. By the [sliding-interval estimate](DEGREE-SCALES.md), the sum over labels of the largest number of their neighbors in any degree interval $`[a,Wa)`$ is $`O(N\log\log(4+d^2W))`$. Hence all but $`o(N)`$ labels have this maximum at most $`d/(2k)`$.

At least $`N/2`$ labels satisfy both conditions for sufficiently large $`d`$. For each, select a point of least degree among its remaining neighbors of degree at least $`L`$, then discard those remaining neighbors of degree less than $`W`$ times the chosen degree. Each step removes at most $`d/(2k)`$ neighbors, including the chosen one. Starting from at least $`d/2`$ gives $`k`$ selected neighbors in increasing order with successive degree ratio at least $`W`$.

Independently color every point uniformly with $`k`$ colors. Keep a label if its $`i`$th selected point has color $`i`$ for every $`i`$, and discard all its unselected incidences. Some coloring retains at least $`N/(2k^k)`$ labels. The four-cycle exclusion guarantees that their supports are distinct and meet pairwise in at most one point.

## Preserving the ratios under deletions

While some present point $`v`$ has current degree less than $`D(v)/B`$, remove it and every incident label. Each removed label is charged only once, to the point whose removal deletes it. Over all points the charge is at most
```math
\sum_v D(v)/B=dN/B=N/(4k^k).
```
The surviving family is nonempty. Discard points outside its supports. Every surviving degree satisfies $`D(v)/B\le D'(v)\le D(v)`$, so the minimum is at least $`L/B=T`$. On every hyperedge,
```math
D'(v_{i+1})\ge D(v_{i+1})/B\ge (W/B)D(v_i)\ge M D'(v_i).
```
All incidence operations were deletions from an admissible graph.

## Expansion from the rarer classes

For $`i<j`$ and $`X\subseteq V_j`$, let $`N_i(X)`$ be the points in $`V_i`$ sharing an edge with $`X`$. Then
```math
|N_i(X)|\ge M^{j-i}|X|.
```
Send one unit per point $`x\in X`$, equally divided among its incident edges, to the $`V_i`$-coordinate of each such edge. Each received contribution at $`u\in V_i`$ is at most $`1/(M^{j-i}D'(u))`$, and $`u`$ is in only $`D'(u)`$ edges. This proves the inequality. Applied to all of $`V_j`$ it gives the same ratio of class sizes. By Hall's theorem one can assign $`\lfloor M^{j-i}\rfloor`$ distinct $`V_i`$-neighbors to each point in $`V_j`$, with all assigned points pairwise distinct.

Even for the union of all classes above $`i`$, the corresponding transport to $`V_i`$ gives every vertex of this union one unit while each point of $`V_i`$ receives at most $`\sum_{h=1}^{k-i}M^{-h}<1/(M-1)`$. This gives disjoint representatives with multiplicity $`\lfloor M-1\rfloor`$ for that whole union. It controls one incidence at each representative. A cycle requires two compatible incidences there and enough other neighbors on the cycle. The [independent transversal model](RANDOM-TRANSVERSALS.md) handles that additional requirement probabilistically; the deterministic case remains open.

[Full conjecture](https://www.erdosproblems.com/642) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
