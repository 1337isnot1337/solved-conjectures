# Causal coverage after enforcing any fixed prefix

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

The [seed sensitivity result](seed-sensitivity.md) forces a constant fractional loss when a missing early mark is prescribed. The following construction shows why a power loss cannot follow from a fixed set of such prescriptions together with approximate coverage.

**Proposition.** Fix $L$ and any Sidon set $P\subseteq[1,L]$. For all sufficiently large prime lengths $M=p(p-1)$ there is a Sidon set $T\subseteq[1,M]$ with $T\cap[1,L]=P$, $\lvert T\rvert\gg_P\sqrt M$, and at most $O_P(M^{5/6}\log M)$ uncovered omissions. Coverage again means an exact earlier witness. In addition, outside one Ruzsa set of size $p-1$, every $x\ge C M^{7/8}\log M$ is either in $T$ or covered. In particular the prescribed prefix may be any fixed initial segment of the actual Mian–Chowla scan.

## The conflicts from the prefix

Use the same cyclic Ruzsa set $S$ as before, and take available marks $V=S\cap(2L,M]$. For each nontrivial pair-sum collision in $P\cup V$, form a hyperedge consisting of its distinct marks in $V$. Such a collision uses both $P$ and $V$, by their separate Sidon properties. It uses at least two distinct marks of $V$. A single occurrence of one available mark already exceeds the sum of any two marks of $P$. If the available mark appeared on both sides we could cancel it. Thus the hyperedges have size two or three.

A three-element edge has exactly one prescribed mark $z\in P$. Write its equation as $z=b+c-a$ with distinct available marks. For each $z$, a vertex can occur in at most one such edge as a negative term, because the sum $z+a$ has a unique unordered representation within $V$. It can occur in at most one edge as a positive term, because the nonzero difference $z-b$ has a unique ordered representation within $V$. The bound of two incidence possibilities per prescribed mark does not require a fixed sign for $z-b$.

There are only $O(\lvert P\rvert^2)$ distinct two-element edges in total. If two prescribed marks occur in the equality, the available marks must lie on opposite sides and have a specified nonzero difference, which occurs at most once. Otherwise the equation must be $2u-v=z$ for $z\in P$ and two distinct available marks $u,v$. Undo the affine shift used for $S$ and write the two CRT components of $z$ as $(r,s)$, with $t=g^r$. If $u$ has field coordinate $w$, the second available mark has coordinate $w^2/t$ by the logarithmic component. The other component gives
```math
w^2-2tw+ts=0.
```
There are at most two solutions, each giving at most one ordered pair. Therefore the graph that joins two vertices when they belong to a common conflict edge has bounded maximum degree depending only on $P$.

## Retaining a disjoint witness family

Consider an $x\notin S\cup P$ greater than $8L$. Use one of the witness families from the previous notes, where the negative interval lies below the positive interval and all terms are larger than $2L$. For the first checkpoint's variable-scale windows it is enough to take $y>32L$. For the uniform box it is enough that $x>8L$. Identify witnesses that interchange the two positive summands. The resulting family consists of disjoint sets of marks in $V$. Discard a witness if its set of marks contains a whole conflict edge.

The number of discarded witnesses is $O_P(1)$. Each two-element edge can spoil at most one witness by their disjointness. A three-element edge must have the full set $`\{a,b,c\}`$ of a witness, with $x=b+c-a$. Its prescribed mark $z$ cannot equal $x$, so it must be $a+b-c$ or $a+c-b$. Then $b$ or $c$ is the specified value $(x+z)/2$. Again disjointness means at most one witness for each $z$ is spoiled. This reasoning includes doubled positive summands, for which the witness has only two vertices.

Select the elements of $V$ independently with probability $1/2$. Retain a selected mark only if it belongs to no conflict edge all of whose vertices were selected. The retained set $V'$ contains no conflict edge, so $T=P\cup V'$ is Sidon. A witness with no whole conflict edge survives whenever we select all its marks and select no other vertices in their conflict-graph neighborhoods. This event has probability bounded below by a positive constant depending only on $P$. Its random coordinates are in a set of bounded size. For a disjoint family of witnesses, each random coordinate occurs in at most a bounded number of those sets, since it can only enter through a witness containing it or one of its graph neighbors. Greedily choose a constant fraction of them with mutually disjoint coordinate sets. The survival events in this subfamily are independent. Thus, for an available witness family of size $r$, the probability that no witness survives is $O_P(\exp(-c_P r))$.

The same local selection gives $\lvert V'\rvert\gg_P p$ with probability tending to one. There are $p-O_L(1)$ available vertices. Choose a family of $\gg_P p$ vertices with disjoint closed graph neighborhoods by greedily removing vertices at graph distance at most two. The independent event that a chosen vertex is selected and all its neighbors are unselected has probability bounded below in terms of $P$. Its success ensures the vertex survives. Chebyshev's inequality applied to the independent indicators proves the claim.

## Two coverage bounds for one choice

Apply the [localized convolution estimate](approximate-causal-coverage.md#local-witness-count) with $y_0=p^{5/3}\log M$. Outside $O(M^{5/6}\log M)$ exceptional positions, the chosen window at $x$ has $\gg p^{1/3}(\log M)^2$ earlier witnesses. This uses the least main term $\rho^3y_0^2$ and the geometric sum of the errors. After removing $O_P(1)$ spoiled witnesses, the survival probability gives probability $o(1)$ of failure at any such $x$, by a union bound over the $M$ positions.

Independently of that estimate, the [uniform pair chart](seed-sensitivity.md#two-witness-boxes) gives $\gg\sqrt p(\log M)^2$ earlier witnesses for every $x\notin S$ above $C M^{7/8}\log M$. The same union bound covers all these positions as well. Consequently there is a single selection with both coverage properties and the asserted size. Omissions in $S$ add at most $p-1$ to the exceptional count.

The remaining source of error has a concrete form. A mark of the underlying cyclic set can be deleted during the prefix repair and may lack a rejection witness among the retained marks. The probabilistic deletion rule can remove a mark in a conflict involving later vertices. The actual scan resolves each conflict chronologically. A useful next test is whether the lexicographic repair keeps enough witnesses for the outsiders while accounting for its deleted marks in increasing order.
