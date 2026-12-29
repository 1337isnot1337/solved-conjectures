# Bermond–Thomassen: the exact degree–order threshold for digons

**Status: exact theorem for the all-digon restriction only.** It is not the degree-only Bermond–Thomassen conjecture, which allows longer directed cycles and remains open. The written proof has an author check only. A separate [research module](https://github.com/1337isnot1337/solved-conjectures/blob/208d0bf9d53a0646fe021e3204fcd2ee4e784e59/research/bermond-thomassen-digons/ExtremalDigons.lean) gives both directions of the degree–order threshold for digons. See the [scope and verification procedure](https://github.com/1337isnot1337/solved-conjectures/blob/208d0bf9d53a0646fe021e3204fcd2ee4e784e59/research/bermond-thomassen-digons/ENDPOINTS.md). No priority claim.

Let $`n\ge2k\ge2`$ and $`0\le d\le n-1`$ be integers. All digraphs here are finite, simple and loopless, and opposite arcs are allowed. Put $`p_0=2k-1`$, $`R=n-p_0`$ and $`h=d-p_0`$. Every $`n`$-vertex digraph with minimum out-degree at least $`d`$ has $`k`$ vertex-disjoint directed two-cycles if and only if
```math
d\ge p_0,\qquad
2d\gt n+k-2,\qquad
\binom R2\lt p_0+nh.
```
This recovers the [sharp minimum-degree digon window](PROOF.md) when $`h=0`$ (the second inequality then follows from the third). The two failures for $`d\ge p_0`$ require different extremal constructions.

## Necessary obstruction to a packing

Suppose $`d\ge p_0`$ and build the graph $`J`$ of bidirected pairs. If its matching number is less than $`k`$, Tutte–Berge gives a set of size $`s`$ with at least $`R+1+s`$ odd components left. Thus $`0\le s\le k-1`$. Let $`m=n-s`$ and $`p=p_0-2s`$. The sum of $`a(a-1)`$ over component sizes $`a`$ is at most $`p(p-1)`$ by collecting all excess over singleton sizes in one largest component. Counting arcs between components once and allowing both arcs within each component gives
```math
0\le m(m-1)+p(p-1)-2m(d-s)=F(s).
```
Indeed each vertex outside the deleted set still sends at least $`d-s`$ arcs there. Expanding,
```math
F(s)=F(0)+(3-2p_0+2h)s+3s^2,
\quad F(0)=R(R-1)-2p_0-2nh,
\quad F(k-1)=(n-k+1)(n+k-2-2d).
```
A convex quadratic is no larger than the maximum of its endpoint values on this interval. If the two strict inequalities hold, both endpoint values are negative, a contradiction. When $`k=1`$, the interval has one endpoint and the same conclusion holds.

## Constructions for the three failures

**Degree below $`p_0`$.** Use a bidirected clique on $`p_0`$ vertices, give every outside vertex all arcs into the clique, and add no others. The minimum out-degree is $`p_0-1`$, and the clique packs just $`k-1`$ digons.

**Nonnegative right endpoint.** Make $`k-1`$ vertices universal in both directions (including among themselves), and put a tournament on the remaining $`n-k+1`$ vertices with all out-degrees differing by at most one. Such a tournament is the cyclic regular tournament for odd order, or obtained by deleting one vertex from one of the next odd order for even order. Its minimum out-degree in the digraph is
```math
k-1+\left\lfloor\frac{n-k}{2}\right\rfloor
=\left\lfloor\frac{n+k-2}{2}\right\rfloor\ge d.
```
Every digon uses a universal vertex, so the packing number is at most $`k-1`$.

**Nonnegative left endpoint.** Use a bidirected clique $`A`$ of size $`p_0`$ and a balanced tournament $`B`$ of size $`R`$ as above. Set $`\ell=h+1`$, which satisfies $`1\le\ell\le R`$ because $`d\le n-1`$. Start with all cross arcs from $`B`$ to $`A`$. Each $`a\in A`$ needs $`\ell`$ arcs reversed to point out of $`A`$, and vertex $`b\in B`$ can afford $`c_b=d_B^+(b)-h`$ reversals. These capacities are nonnegative, differ by at most one, and sum to at least $`p_0\ell`$: indeed $`\binom R2\ge p_0+nh`$ gives this sum, and it gives average tournament out-degree greater than $`h`$, so the balanced minimum is at least $`h`$. We may truncate capacities at $`p_0`$, since no pair is reversed twice. The truncated capacities still differ by at most one and total at least $`p_0\ell`$: if truncation reduces any capacity, all truncated capacities equal $`p_0`$ by balance, and $`\ell\le R`$.

To assign reversals, order the $`R`$ labels cyclically and give each successive $`a`$ its own consecutive block of $`\ell`$ labels in the periodic sequence, starting a new block where the previous block stopped. No block repeats a label. The resulting column loads differ by at most one, have total $`p_0\ell`$, and after relabelling the tournament vertices fit the truncated capacities. For the last point, if balanced load and capacity vectors have the same floor then there are at least as many high-capacity positions as high-load positions; if the capacity floor is higher, every pairing fits. Reverse precisely the assigned arcs. Then every $`a`$ sends $`p_0-1+\ell=d`$ arcs and every $`b`$ sends at least $`p_0+h=d`$. No digon meets $`B`$, and $`A`$ permits only $`k-1`$ digons.

## Scope and prior work

The classical Tutte–Berge deficiency formula supplies the obstruction; the new step here is its exact endpoint reduction and explicit realization at each endpoint. The [published near-order proof](https://github.com/1337isnot1337/solved-conjectures/pull/2110) already treated the sharp threshold at $`d=2k-1`$ and rescued a larger range with a triangle. Other relevant primary sources are [the 1981 conjecture](https://doi.org/10.1002/jgt.3190050102) and [the 2026 asymptotic theorem](https://arxiv.org/abs/2610.11517v1). A bounded literature search did not establish priority for the exact degree–order formulation. Neither endpoint construction is asserted to exclude packings using longer cycles.
