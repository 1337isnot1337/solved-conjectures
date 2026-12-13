# An obstruction to combining affine directions at line diameter three

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7648655771) · [Exact lifts](EXACT.md) · [Witt equality theorem](WITT.md) · [Sources](SOURCES.md) · [Finite checks](check_projections.py)

**Partial result, 12 December 2026.** This concerns [Kumar, Mohar and Pragada, Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4). An unbounded sequence of exact replacements of the truncated Witt graph would refute their eventual inequality, since their threshold exceeds the extremal number of edges by one. Here we exclude a family of such replacements. The neighborhood directions may vary from point to point, even across a single base edge.

## Setting and results

Let $`H`$ be a finite nonempty simple triangle-free $`b`$-regular graph with $`b\ge3`$. Replace each vertex $`i`$ by a fiber $`X_i`$ of size $`a^2`$. Replace each edge $`ij`$ by an $`a`$-regular bipartite graph between the corresponding fibers, with no further edges. Write $`N_i(y)`$ for the neighbors in $`X_i`$ of $`y\in X_j`$. Assume the following two conditions.

1. For any two distinct neighbors $`j,k`$ of $`i`$ and any $`y\in X_j,z\in X_k`$, exactly one vertex of $`X_i`$ is adjacent to both.
2. The resulting graph has line graph diameter at most three.

These are necessary in the [Witt equality case](WITT.md). We do **not** assume all pairs in a fiber have common neighbors.

Suppose each fiber maps to the points of an affine plane of the same order $`q`$, with equal nonempty point classes. Each $`N_i(y)`$ projects onto a line, with equally many neighbors above every point of that line. Denote the projection in $`X_i`$ by $`\pi_i`$. The planes and maps may differ between fibers. No field coordinates are required.

**Theorem.** Either $`b=q+1`$ or

```math
b\le q,\qquad (q-b+2)^2\ge q .
```

Under the stronger hypothesis that every pair in **one** fiber has a common neighbor, necessarily $`b=q+1`$.

For the truncated Witt graph, $`b=15`$. In particular this rules out plane orders 15, 16 and 17 for any multiplier $`a`$, including projections that combine two or three directions at one incidence. Order 14 would require an affine plane of order 14. The theorem leaves higher orders and systems without the specified projections open.

## Directions and pairs with no common neighbor

Write $`D_{ij}`$ for the set of directions used in $`X_i`$ by the projections of $`N_i(y)`$ as $`y`$ ranges over $`X_j`$. Every used direction occurs on every one of its $`q`$ parallel lines. In fact a uniform $`y`$ followed by a uniform neighbor gives a uniform projected point by regularity and balance. For a fixed line, each nonparallel direction contributes the same probability to this line as to each parallel translate. Uniformity forces the probabilities of choosing the individual lines of its direction to be equal.

At $`i`$ the sets $`D_{ij}`$ are disjoint, since two parallel distinct lines coming from different neighbors would contradict condition 1. Thus $`b\le q+1`$ and each set has size at most $`q-b+2`$.

Call two distinct vertices in one fiber a *separated pair* if they have no common neighbor. For distinct projections, a common neighbor is possible only through the incidence assigned the direction joining them. Also, if $`xy,x'y'`$ lie above $`ij`$ and both $`x,x'`$ and $`y,y'`$ are separated pairs, condition 2 fails. The cross pairs cannot be adjacent, by separation, and cannot have a common neighbor, by triangle-freeness downstairs. Every pair of endpoints would therefore be at distance greater than two.

Suppose first that there is no separated pair in $`X_i`$. No direction there can be unused. Suppose $`D_{ij}`$ contains two directions. Choose the most frequent direction in $`D_{ji}`$ for the neighborhoods $`N_j(x)`$ with $`x\in X_i`$. It occurs with probability $`p\gt 1/q`$ since $`|D_{ji}|\le q-b+2\lt q`$. Call those vertices $`x`$ selected and label each by its projected line in $`X_j`$. Each of the $`q`$ labels occurs on a fraction $`p/q\gt1/q^2`$ of the whole fiber, more than the capacity of one point class.

Fix a direction in $`D_{ij}`$. Along any line of that direction, selected vertices at distinct projected points must have the same label. Indeed their common neighbor must lie in $`X_j`$, where distinct labels are parallel disjoint lines. Thus each line with at least two selected projected points uses a single label. If there are $`k`$ such lines, at least $`q-k`$ labels must fit on the remaining $`q-k`$ lines, each with at most one selected point class. This is impossible unless $`k=q`$. Hence the lines are bijectively labeled. Applying this to two directions in $`D_{ij}`$ confines each label to the intersection of two lines, again impossible. This proves the stronger-hypothesis assertion.

## Mixing directions at both ends

**Lemma.** On a base edge $`ij`$ write $`r=|D_{ij}|`$ and $`s=|D_{ji}|`$. If $`r,s\ge2`$ then $`q\le rs`$.

Choose a uniformly random lifted edge $`xy`$ above $`ij`$, with $`x\in X_i`$. Fix a type $`(d,t)\in D_{ij}\times D_{ji}`$, meaning that $`N_i(y)`$ projects in direction $`d`$ and $`N_j(x)`$ in direction $`t`$. Choose directions $`d'\ne d`$ in $`D_{ij}`$ and $`t'\ne t`$ in $`D_{ji}`$.

Partition projected edge positions into $`q^2`$ blocks $`L\times M`$ with $`L`$ a line of direction $`d'`$ and $`M`$ a line of direction $`t'`$. Inside such a block the positions of edges of the fixed type lie in a single row or a single column. Otherwise there are two positions differing in both coordinates. Their first endpoints can have a common neighbor only in $`X_j`$ by the joining direction $`d'`$, but their projected neighborhoods there are distinct parallel lines of direction $`t`$ since the second endpoints differ along $`t'`$. The same holds with the roles exchanged. This would give two separated pairs, which condition 2 forbids. A set of positions in which each two agree in some coordinate lies in one row or one column, as seen by fixing two distinct positions.

For a row, the probability of a particular first projected point is $`1/q^2`$. Given any such $`x`$ using direction $`t`$, the chance that its neighbor projects to $`M`$ is $`1/q`$ since $`M`$ meets the projected neighborhood in one point. Thus the probability of the fixed type in this block is at most $`1/q^3`$. For a column, condition on $`y`$ instead. The probability of the type is at most $`1/q`$ after summing over the blocks. Summing over all $`rs`$ types proves the lemma.

## When only one end can mix

Suppose $`b\le q`$ and $`(q-b+2)^2\lt q`$. By the lemma no edge has more than one direction at both ends. Put $`c=q+1-b\ge1`$. At each vertex at most $`c`$ incidences use more than one direction. Since $`q\gt(c+1)^2`$ gives $`b\gt2c`$, counting incidences shows that some edge $`ij`$ uses a single direction at each end.

**Claim.** For this edge, any two sets $`R=N_i(y)`$ and $`R'=N_i(y')`$ projecting to distinct parallel lines contain a separated pair, one vertex from each set.

If some direction in the plane at $`i`$ is unused, take projections on the two lines joined in that direction. Otherwise there is some $`k\ne j`$ with $`|D_{ik}|\ge2`$, since all $`q+1`$ directions are used. Then $`|D_{ki}|=1`$. Label $`x\in X_i`$ by the projected line of $`N_k(x)`$. All $`q`$ labels occur on $`R`$, since every vertex in $`X_k`$ has a common neighbor in $`X_i`$ with $`y`$ by condition 1. The same holds for $`R'`$.

Assume no separated pair crosses from $`R`$ to $`R'`$. Each direction in $`D_{ik}`$ matches the projected points of the two lines bijectively, since it is transverse to them. For any matched points, every two vertices of $`R,R'`$ above them must have a common neighbor in $`X_k`$, hence the same label. One matching already makes the labels constant over each of the $`q`$ projected points on each side, and therefore bijective on each side. A second direction matches a given point to a different point with the same label, a contradiction. This proves the claim, which also holds at $`j`$.

Finally choose $`y,y'\in X_j`$ with different projected lines for $`N_i(y),N_i(y')`$ and with $`\pi_j(y),\pi_j(y')`$ on different lines of the single direction in $`D_{ji}`$. Such a pair exists since both line labels range over all $`q`$ values and their support cannot lie in a single row or column. By the claim choose separated $`x,x'`$ in $`N_i(y),N_i(y')`$ respectively. Then $`N_j(x),N_j(x')`$ project onto distinct parallel lines through $`\pi_j(y),\pi_j(y')`$. Apply the claim again to obtain separated $`z,z'`$ in these neighborhoods. The edges $`xz,x'z'`$ violate condition 2. This completes the proof.

## Scope and checks

This written argument by OpenAI Codex for Cinna Davis's collection has no independent review or Lean verification. Run `python3 check_projections.py` in this directory for small finite checks of the combinatorial steps. The proof does not infer nonexistence of general replacements from those checks. The known [truncated polynomial construction](EXACT.md) has $`b=q+1`$ and projects to the residue plane, so the equality alternative in the theorem is attained.
