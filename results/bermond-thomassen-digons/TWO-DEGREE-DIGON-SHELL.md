# The two-degree digon threshold and an almost-tournament shell

**Status:** completed degree/order results and a structural reduction for Bermond–Thomassen. Written self-audit; no independent review, formalization, priority claim, or general resolution.

All digraphs are finite, simple and loopless. Let $`J`$ be the undirected graph of opposite arc pairs in $`D`$. We call those pairs digons. Write $`n=|V(D)|`$, and write $`\tau=\min_v(d_D^+(v)+d_D^-(v))`$ for minimum total degree. For a vertex of $`J`$,
```math
d_J(v)=d_D^+(v)+d_D^-(v)-(n-1)+m_D(v),
```
where $`m_D(v)`$ is the number of vertices not joined to $`v`$ in either direction. In particular $`\delta(J)\ge\tau-n+1`$.

## Sharp total-degree threshold for digons

For $`n\ge2k`$, minimum total degree $`\tau\ge n+k-1`$ guarantees $`k`$ disjoint digons, and the threshold is sharp. In a simple graph of minimum degree at least $`r`$, a maximum matching has size at least $`\min(r,\lfloor n/2\rfloor)`$: otherwise two unmatched vertices $`x,y`$ have no edges to other unmatched vertices, and send at most two edges in total to each matched pair, because three such edges would give an augmenting path of length three. Thus $`2r\le d(x)+d(y)\le2|M|`$. Applying this with $`r=k`$ proves the guarantee.

For sharpness, make $`k-1`$ vertices universal in both directions, and put a tournament on all the others. Every vertex in the tournament has total degree $`n+k-2`$, and no digon avoids the universal set. In particular, minimum in- and out-degree both at least $`2k-1`$ guarantee $`k`$ digons through order $`3k-1`$. The guarantee of digons fails already at order $`3k`$: in the same construction use the regular cyclic tournament on $`2k+1`$ outside vertices, so each has both degrees $`k+(k-1)=2k-1`$. This is not an obstruction to using a longer cycle.

## A general transfer and the linear order range

Let $`f(t)`$ denote the least minimum out-degree forcing $`t`$ disjoint directed cycles, and suppose bounds $`f(t)\le 2t-1+h`$ are available for all $`1\le t\le s`$, with $`1\le s\le k`$ and $`h\ge0`$. If $`n\ge2k`$, $`\delta^+(D)\ge2k-1+h`$ and $`\tau\ge n+k-s-1`$, then $`D`$ has $`k`$ disjoint directed cycles.

Indeed, the mutual graph has minimum degree at least $`k-s`$. If a maximum matching has size at least $`k`$ there is nothing to prove. Otherwise let its size be $`a`$. Then $`k-s\le a\le k-1`$. Remove the $`a`$ digons. The complement has minimum out-degree at least $`2(k-a)-1+h`$ and is nonempty. Apply the given bound at $`t=k-a`$ and adjoin the removed digons.

In particular, using the known cases through three, a digraph with minimum in- and out-degree at least $`2k-1`$ has $`k`$ cycles whenever $`2k\le n\le3k+2`$. For $`k\le3`$ use the known general result directly. Otherwise set $`s=3,h=0`$, since $`4k-2\ge n+k-4`$ in this range. This applies even with the weaker combination of out-degree $`2k-1`$ and total degree $`4k-2`$. Beyond this range the transfer is a conditional reduction to smaller packing parameters, not a proof at the exact degree for every order.

## Structure when the digon packing fails near order three times the target

Suppose $`n=3k+j`$ with $`0\le j\le k-2`$, $`\delta^+(D)\ge2k-1`$, $`\tau\ge4k-2`$, and $`J`$ has no matching of size $`k`$. Then there is a set $`S`$ of size $`k-1-t`$ for some $`0\le t\le j`$ with these properties:
- All but at most $`3t`$ vertices of $`D-S`$ belong to no digon in $`D-S`$.
- Each such vertex is nonadjacent to at most $`j-t`$ others in $`D-S`$. The exceptional vertices are nonadjacent to at most $`j+t`$ others.

To prove this, the [Tutte–Berge formula](https://homepages.cwi.nl/~lex/files/tutteb.pdf) gives a set of size $`s\le k-1`$ with at least $`k+j+2+s`$ odd components in $`J-S`$. Put $`t=k-1-s`$. Each component has size at least $`\delta(J)-s+1\ge t+1-j`$. If $`t>j`$, set $`r=t-j`$. At least $`2k+1-r`$ odd components each have size at least $`r+1`$. This would require
```math
(2k+1-r)(r+1)\le n-s=2k+2j+1+r,
```
or $`r(2k-1-r)\le2j`$. But $`1\le r\le k-1-j`$ makes the left side at least $`2k-2\gt2j`$. Hence $`t\le j`$.

The remainder has $`2k+j+1+t`$ vertices and at least $`2k+j+1-t`$ odd components. Beyond one vertex per odd component there are at most $`2t`$ vertices. A nonsingleton odd component of size $`a`$ uses $`a-1`$ of this excess and has $`a\le3(a-1)/2`$. An even component uses all its vertices as excess. Thus at most $`3t`$ vertices are not isolated in $`J-S`$, and all components have size at most $`2t+1`$. Minimum total degree in $`D-S`$ is at least $`4k-2-2s=2k+2t`$. In the displayed degree identity on $`D-S`$, the mutual degree is zero at an isolated vertex and at most $`2t`$ otherwise. This gives the stated nonadjacency bounds.

At $`j=0`$ we get $`t=0`$, every outside vertex is mutually adjacent to every vertex of $`S`$ by its degree in $`J`$, and the outside vertices form a regular tournament on $`2k+1`$ vertices. For the last assertion, there are no outside digons or missing pairs, and the out-degree outside is at least $`k`$, hence exactly $`k`$ by averaging. Choose a directed triangle there, then pair each of the $`k-1`$ vertices of $`S`$ with a different leftover outside vertex. This realizes a packing with $`k-1`$ digons and one triangle in the precise equality structure. A regular tournament on at least three vertices has a triangle: it is not transitive, and any shortest directed cycle in a tournament is a triangle.

The maximum matching argument is standard, and the upper endpoint examples use the same universal-vertex construction as the [out-degree-only digon result](DIGON-DEGREE-ORDER.md). The [1981 conjecture](https://doi.org/10.1002/jgt.3190050102), [Bai et al. for three cycles](https://doi.org/10.1137/18M1186356), and the [2026 asymptotic bound](https://arxiv.org/abs/2610.11517v1) provide context. No earlier identical two-degree shell was found in a bounded search; no priority is claimed. The audit checked matching size exceptions, both ends of the order range, odd-component excess accounting, and the degree identity after deleting the barrier.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/4d1ab2a97e6c2607ad27c4bcd2410aa6cb1b66af/research/bermond-thomassen-two-degree-digon-shell.md), blob `61a3486c8644e15665120fc8cbabff419d8fe6d2`.
