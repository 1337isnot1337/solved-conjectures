# Bermond–Thomassen conjecture: sharp digon threshold and a larger triangle-rescue range

**Source update, 29 December 2026.** [Jiangdong Ai and Xiangjie Yi](https://arxiv.org/abs/2612.36586) report the degree threshold $`2k-1`$ for all $`k\ge10^{9000}`$, allowing cycles of any length. Their theorem leaves smaller values of $k$ to separate arguments.

**Status: structural partial.** Both numbered statements have a [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/881379f2e434ec64d831e08d3cca420ffdb59c87/lean/Conjectures/BermondThomassenDigons.lean). There is no independent review or priority claim.

Let $`D`$ be a nonempty finite simple loopless digraph, allowing opposite arcs. Write $`d=2k-1`$ and $`n=d+r`$ with $`\delta^+(D)\ge d`$; necessarily $`r\ge1`$. A digon is a directed cycle of length two.

1. Every such $`D`$ packs $`k`$ vertex-disjoint digons if $`r(r-1)<2d`$. This range is sharp for a guarantee using digons only.
2. For $`d\ge9`$, every such $`D`$ packs $`k`$ vertex-disjoint directed cycles if $`r(r-1)<4d-6`$. In that larger range, either take $`k`$ digons or take one directed triangle and $`k-1`$ digons.

## A counting inequality for a failed digon packing

Make an undirected graph $`J`$ on the same vertices by putting an edge precisely when the two opposite arcs are present. If $`J`$ has no matching of size $`k`$, the Tutte–Berge formula gives a set $`S`$ of size $`s`$ such that the number $`q`$ of odd components of $`J-S`$ satisfies $`q-s\ge n-2(k-1)=r+1`$. Put $`m=n-s`$ and $`p=d-2s`$. There are at least $`q`$ components, hence $`m\ge q`$ and $`p\ge1`$.

Let the component sizes be $`a_1,\ldots,a_t`$. The sum $`\sum_j a_j(a_j-1)`$ is at most $`p(p-1)`$: for fixed total and at least $`q`$ nonempty parts it is maximized with one part of size $`m-q+1\le p`$ and all other parts singletons. This follows by moving a unit from a smaller nonsingleton part to a largest part until only one is nonsingleton. Between distinct components each pair of vertices contributes at most one arc, otherwise it gives an edge of $`J-S`$. Counting outgoing arcs from vertices outside $`S`$ after deleting the at most $`s`$ arcs per vertex towards $`S`$ yields
```math
2m(d-s)\le m(m-1)+\sum_j a_j(a_j-1)\le m(m-1)+p(p-1).
```
In particular,
```math
0\le r(r-1)-2d-(2d-3)s+3s^2.
```
The identity follows by subtracting $`2m(d-s)`$ from the last expression and using $`m-p=r+s`$. Since $`0\le s\le(d-1)/2`$, the final two terms together are nonpositive for $`d\ge3`$. For $`d=1`$, necessarily $`s=0`$. This proves the digon guarantee.

For sharpness, if $`r(r-1)\ge2d`$, start with a bidirected clique $`A`$ of order $`d`$ and any tournament on $`r`$ vertices $`B`$. Assign each vertex of $`A`$ to one vertex $`b`$ in $`B`$, with at most $`d_B^+(b)`$ vertices assigned there; this is possible because the capacities sum to $`\binom r2\ge d`$. Direct each $`A,B`$ pair from $`A`$ only for the assigned pair, and from $`B`$ otherwise. Each vertex in $`A`$ sends $`d-1`$ arcs internally and exactly one out. Each vertex in $`B`$ has out-degree at least $`d`$ by the capacity bound. No digon meets $`B`$, so at most $`k-1`$ disjoint digons exist. This is not a counterexample to the directed-cycle conjecture.

## Recovering a triangle past the digon boundary

Assume $`d\ge9`$ and $`r(r-1)<4d-6`$, and suppose the digon matching fails. Write $`E=r(r-1)-2d`$, so $`E<2d-6`$. For $`1\le s\le(d-1)/2`$, the function $`(2d-3)s-3s^2`$ is concave. Its values at the two endpoints are $`2d-6`$ and $`(d-1)(d-3)/4`$, respectively; both are at least $`2d-6`$ for $`d\ge9`$. The counting inequality therefore forces $`s=0`$.

Now there are at least $`r+1`$ components in $`J`$, each of size at most $`d`$. If every component had size at most $`d-1`$, the largest possible sum of $`a_j(a_j-1)`$ would be $`(d-1)(d-2)+2`$: move mass to the largest part up to its cap, then to the next, leaving at least $`r+1`$ parts. This would decrease the earlier upper bound $`d(d-1)`$ by $`2d-4`$, which exceeds $`E`$. Thus a component $`A`$ of size $`d`$ exists, and all $`r`$ vertices in $`B=V(D)\setminus A`$ are singleton components. In particular no digon meets $`B`$.

Write $`T=d(d-1)-|E(D[A])|`$, the number of missing ordered arcs in $`A`$. Every vertex of $`A`$ sends at least one arc to $`B`$, and summing gives at least $`d+T`$ arcs from $`A`$ to $`B`$. Vertices of $`B`$ send at least $`dr`$ arcs in total. At most $`dr`$ arcs cross between $`A`$ and $`B`$ in either direction combined, and there are at most $`\binom r2`$ arcs internal to $`B`$. It follows that $`T\le\binom r2-d=E/2<d-3`$.

For $`a\in A`$, let $`C_a`$ be the vertices $`b\in B`$ missing the arc $`b\to a`$. For $`b\in B`$, let $`L_b`$ count the sets $`C_a`$ containing $`b`$. Then $`L_b\le d_B^+(b)`$ by the out-degree requirement at $`b`$. Choose one out-neighbor $`b(a)\in B`$ for each $`a\in A`$, and set $`\ell_b=|\{a:b(a)=b\}|`$. There is no cross digon, so $`b(a)\in C_a`$ and $`\ell_b\le L_b`$.

If there is no triangle $`a\to b(a)\to b'\to a`$, each out-neighbor of $`b(a)`$ in $`B`$ lies in $`C_a`$. As $`b(a)`$ itself belongs to $`C_a`$ and there are no loops, $`\ell_{b(a)}\le L_{b(a)}\le d_B^+(b(a))\le |C_a|-1`$. Summing gives
```math
\frac{d^2}{r}\le \sum_b\ell_b^2\le\sum_a(|C_a|-1)
\le\binom r2-d=E/2\lt d-3.
```
But $`r<d`$ under the assumed range and $`d\ge9`$, a contradiction. After taking this triangle, the $`d-1`$ remaining vertices of $`A`$ have a simple digon graph missing at most $`T`$ edges from a complete graph. A uniformly random perfect matching of the complete graph uses any given edge with probability $`1/(d-2)`$, so the expected number of missing edges it uses is at most $`T/(d-2)<1`$. A matching avoiding every missing edge exists and gives the other $`k-1`$ cycles.

## Prior art and remaining scope

The target is [Bermond and Thomassen's 1981 conjecture](https://doi.org/10.1002/jgt.3190050102), and the matching step is the classical Tutte–Berge formula, not a novelty claim. [The October 2026 asymptotic theorem](https://arxiv.org/abs/2610.11517v1) changes the degree threshold by a sublinear error; the present proof instead retains the exact out-degree threshold under an order bound. [The August relaxation](https://arxiv.org/abs/2608.12948v1) allows one backward arc even when the order is unrestricted. The [Open Problem Garden statement](https://garden.irmacs.sfu.ca/op/the_bermond_thomassen_conjecture) and the [Left to Solve fidelity review](https://lefttosolve.com/p/opg-the-bermond-thomassen-conjecture) distinguish the real problem from the empty-graph mistranslation. The large-order and oriented-digraph regimes are not addressed here. A bounded search did not verify an earlier statement of these specific order thresholds; no priority claim.
