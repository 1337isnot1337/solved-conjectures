# The adjacent five-ear budget

**Erdős–Gyárfás, issue #296. Partial structural checkpoint; self-audited only, not independently reviewed.** No resolution of the conjecture and no priority claim. This extends the three-edge interval in [the least conformal-cycle argument](LEAST-CONFORMAL-CYCLE-EARS.md), also tracked in PR #2101.

Let $G$ be finite simple cubic bipartite with no power-of-two cycle. Let $C$ be a shortest conformal cycle whose length $n$ is divisible by four, with an alternating witness perfect matching $M$. Here conformal means that the graph after removing the cycle vertices admits a perfect matching. Write $P$ for the next power of two above $n$. List the three-edge exterior alternating ears as replacements for their three-edge short rim arcs, as in the companion proof. In cyclic order their start positions differ by at least two, never by three, and maximal runs of exact step two have positive sizes $k_1,\dots,k_r$. Write $D=\sum_i(k_i-1)$, including $D=0$ when there are no ears. In the dyadic-free case there is no full cyclic run, by the companion bound on the number of ears.

Call a rim vertex **free** if it is not an endpoint of any three-edge exterior alternating ear. Call a five-edge exterior alternating ear **eligible** if it goes between two adjacent free rim vertices. Its two internal $M$-edges are distinct exterior matching blocks. Contract the matching on the exterior and orient nonmatching edges from left to right in the original bipartition. Let $H$ contain a directed arc for each exterior edge that occurs between the two blocks of at least one eligible ear, keeping one eligible ear as a witness for each arc. Put $\nu=\nu(H)$, the maximum number of arcs with disjoint block endpoints, and $e=|E(H)|$.

**Budget.** The underlying graph of $H$ is bipartite, with all arcs between disjoint tail and head classes and maximum undirected degree two. In particular,

```math
D+2\nu \le (P-n)/2-1,
\qquad
e \le 2\left\lfloor\frac{(P-n)/2-1-D}{2}\right\rfloor.
```

At sharp three-ear saturation $D=(P-n)/2-1$, not even one eligible ear can occur.

## Proof

If an exterior matching block has both an incoming rim attachment and an outgoing rim attachment, these yield a three-edge alternating ear. Moreover every rim attachment of that block is then an endpoint of a three-edge ear, by combining it with an attachment of the opposite orientation. It cannot occur as either endpoint of an arc of $H$: the matching block at each end of an eligible ear is attached to a free rim vertex. Every tail is therefore of one rim-attachment orientation and every head of the other. They have at most two available nonmatching edges on their respective emitting or receiving vertex by cubicity. The graph has no repeated arc from one block to the same other block by simplicity. Its components are paths and even cycles, and alternating edge colors give $\nu\ge\lceil e/2\rceil$. Disjoint witness arcs give ears with disjoint interiors. They also give distinct rim endpoints since each rim vertex has only one exterior edge. A witness interior cannot meet a three-ear interior block, since those have both orientations of rim attachment.

Replace a proper run of $k$ three-edge ears on rim vertices $0,\dots,2k+1$ in the local cyclic coordinate. Its three-ear endpoints are precisely the evens $0,2,\dots,2k-2$ and odds $3,5,\dots,2k+1$. Hence the only candidate free vertices within the run are $1$ and $2k$, adjacent within the arc only for $k=1$. No free-to-free edge can straddle a run boundary since each terminal is occupied. Thus the rim edge bypassed by an eligible ear is either in a seam outside every run or the middle edge of a singleton run. Leave every singleton on its original rim arc. This loses no gain, and every selected bypassed edge remains on the cycle for every choice of run gains.

By taking either the rim in each run or its first $g+1$ ears for positive $g\le k-1$ (following the intervening rim edge backward), the companion interval construction gives every increment $2a$ for $0\le a\le D$. Take a matching of $\nu$ witness arcs. Replace any $b$ of the bypassed rim edges by their five-edge witnesses. The interiors are disjoint in all the requisite ways, so all resulting cycles are simple, with lengths

```math
n+2a+4b,\qquad 0\le a\le D,\quad 0\le b\le \nu.
```

They need not all be conformal, and conformality is not used to conclude an obstruction. If $D\ge1$, the integer intervals $[2b,2b+D]$ together cover $[0,D+2\nu]$. If $D=0$, they cover the even integers in that range. Since $(P-n)/2$ is even, either case realizes a $P$-cycle when $D+2\nu\ge(P-n)/2$. This proves the first inequality and hence the second.

## Boundaries of the argument

This does not assert that a cubic completion provides an eligible ear. Except for the explicitly treated three-ear-run configuration below, five-edge ears over five rim edges are not covered. Ears using a three-ear port and longer ears are also not covered. In particular the [sharp local scaffold](SHARP-SHORT-EAR-SCAFFOLD.md) need not extend to a cubic bipartite graph satisfying these constraints. The next structural question is whether its unused ports can be completed without any eligible ear or an overlapping ear configuration supplying the missing gain.

Prior-art context: [Erdős’s original formulation](https://doi.org/10.1016/S0012-365X(96)00173-2), [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), [MathLab’s structural study](https://hexagonmath.org/pdf/2612.01080v1), and [Olsen’s computational/structural notes](https://github.com/mcolsen/erdos-gyarfas). Targeted searches for conformal ears, five-edge replacements and dyadic cycles did not verify a prior proof of this budget or a resolution of #64. This is not a priority assertion or an exhaustive negative finding.

The [physical replay](verify_adjacent_five_ear_budget.py) constructs the mixed cycles explicitly: 120,537 cycles over 1,080 subcubic fixtures, including 1,034 fixtures realizing the designated power of two. It does not certify a cubic completion.

## Extension: a five-ear inside a three-ear run

The same budget holds if **eligible** includes a second type: a five-edge exterior alternating ear between the two free sites of a run of exactly three three-edge ears. The earlier adjacent-edge type remains eligible. Retain one witness of either type per exterior arc when defining $H$. All role and degree arguments still apply, since both endpoints are free.

In local run coordinates $0,\ldots,7$, the second type connects sites $1$ and $6$. Without it the run has terminal paths of lengths $7,9,11$. With it, there is also a length-$`15`$ terminal path: traverse the short ear $0\to3$, follow the rim $3\to4\to5$, traverse the short ear backward $5\to2$, take rim edge $2\to1$, traverse the long ear $1\to6$, and take rim edge $6\to7$. Every used rim vertex appears once and all ear interiors are disjoint. The length is $3+2+3+1+5+1=15$. The extra gain over the usual maximum $11$ is four. No adjacent-edge witness overlaps the interior of such a run on the rim, since its free sites are not adjacent.

Given a matching of $\nu$ witness arcs, suppose $j$ are of the second type and $s=\nu-j$ of the first. The $j$ second-type witnesses belong to distinct runs, because the two free sites in each have unique exterior edges and selected witnesses have distinct rim endpoints. For each such run, the gains over its rim arc, in **units of half the length increment**, include $0,2,4$. All other runs together provide every integer gain between $0$ and $D-2j$. The $s$ selected adjacent-edge witnesses provide $0,2,\dots,2s$. By restricting the other runs to their even total gains, we realize every even gain from zero through the largest even integer at most $D+2\nu$. The target $(P-n)/2$ is even. Thus the displayed budget still holds with this enlarged $H$.

The two types are not interchangeable as terminal-path constructions. The first makes a single rim edge four longer; the second changes a seven-edge run arc to a 15-edge path through **three** exterior ears and needs the even-target argument above. The remaining five-edge ears between nonadjacent free sites outside the specified three-ear runs are not covered.
