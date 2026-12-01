# Excluding every point-transitive plane at a positive proportion of orders

Let $T$ be the integers $q$ for which no projective plane of order $q$ has a group of collineations transitive on its points. Even among the orders congruent to zero or three modulo four, the lower fraction of orders in $T$ is at least one quarter. In terms of all integers,
```math
\liminf_{X\to\infty}\frac{1}{X}
\#\{q\le X:q\in T,\ q\equiv0\text{ or }3\pmod4\}\ \ge\ \frac18.
```

These are the residues on which the Bruck–Ryser sum-of-two-squares condition gives no restriction. Combining both obstructions, $T$ has lower natural density at least $5/8$. This statement rules out *all* transitive groups at the counted orders, regardless of their point stabilizers. The [earlier uniform sieve](symmetry-obstruction.md) rules out a narrower class of groups at a larger set of orders. Neither estimate establishes unbounded gaps between orders of all planes. [Bruck and Ryser](https://doi.org/10.4153/CJM-1949-009-2)

## When a prime-order collineation would have to fix a subplane

Write $V(z)=z^2+z+1$. Suppose a prime $\ell>3$ divides $V(q)$ and some prime $p$ in the square-free part of $q$ has even multiplicative order modulo $\ell$. If the plane has a transitive group then $\ell$ divides the order of that group, so Cauchy's theorem supplies a collineation of order $\ell$. Lander's fixed-point theorem gives it at least one fixed point. [Lander](https://doi.org/10.1112/jlms/s2-24.2.193)

The residue $q$ modulo $\ell$ has order three. Hence the least nonnegative residue of $q+1$ is at least three: residues zero, one or two would require $q$ congruent to $-1,0$ or $1$, respectively. Each fixed point lies on at least three fixed lines, since its pencil has size $q+1$ and the nontrivial orbits have length $\ell$. Every fixed line contains at least three fixed points for the same reason. Joins of fixed points and meets of fixed lines are fixed. These fixed elements form a subplane: take a triangle, choose a third point on one side, and then a third point on its join with the opposite vertex to obtain a quadrangle. The subplane is proper because the collineation is nonidentity.

If the fixed subplane has order $s$, counting fixed points on any of its lines gives $s\equiv q\pmod\ell$. Also $s^2\le q$. Indeed, choose an ambient point outside the subplane on one of its lines. Its joins to the $s^2$ subplane points off that line are distinct. Otherwise a second subplane line would intersect the first at an external point. There are only $q$ such other lines available. In particular $\ell$ must divide $V(s)$ for some $s\le\sqrt q$. This prime-by-prime test does not require identifying a normal subgroup or classifying transitive groups.

For example, $q=35$ and $\ell=13$ pass the divisibility test. The prime $5$ divides $35$ once and its square is minus one modulo 13. A fixed subplane would have order congruent to nine modulo 13 and at most $\sqrt{35}$. This rules out point transitivity regardless of the stabilizer.

## Counting orders

For large $X$ keep primes $\ell$ between $Y=\sqrt X(\log X)^2$ and $X$. Discard those dividing $V(s)$ for any positive integer $s\le\sqrt X$. There are at most $\sqrt X$ discarded primes, since $V(s)\le X+\sqrt X+1<Y^2$. Their total weight $\sum (\log\ell)/\ell$ is at most $\sqrt X\log X/Y=o(1)$. Every surviving prime eliminates transitivity whenever it meets Lander's condition and divides $V(q)$ for $q\le X$.

Fix a finite set $P$ of primes congruent to one modulo four, excluding three. Put $M=4\prod_{p\in P}p^2$. First restrict $q$ to a fixed residue $a$ modulo $M$. Let $d(a)$ count the primes $p\in P$ dividing $a$ exactly once. Among primes $\ell$ coprime to $3M$, the conditions
```math
\ell\equiv1\pmod3,\qquad
\left(\frac{\ell}{p}\right)=-1\ \text{for at least one such }p
```
select a fraction $(1-2^{-d(a)})/2$ of the reduced residue classes modulo $3M$, by the Chinese remainder theorem. Quadratic reciprocity makes $p$ a nonresidue modulo $\ell$, giving even multiplicative order. For each such $\ell$ there are two roots of $V$ modulo $\ell$. Counting $q\le X$ in the two combined classes modulo $M\ell$ gives $2X/(M\ell)+O(1)$.

Weight each counted pair $(q,\ell)$ by $\log\ell$. By the prime number theorem in fixed arithmetic progressions and partial summation, the prime weight $\sum_{Y<\ell\le X}(\log\ell)/\ell$ in the selected classes is
```math
\frac{1-2^{-d(a)}}{2}\big(\log X-\log Y\big)+o_P(\log X).
```
The discarded primes have negligible weight. The errors from counting integer representatives contribute $O_P(X)$ in total since $\sum_{\ell\le X}\log\ell=O(X)$. For a set $A$ of allowed residues $a$, the resulting total pair weight is therefore
```math
\frac{X\log X}{2M}\sum_{a\in A}(1-2^{-d(a)})+o_P(X\log X).
```

All counted pairs give $q\in T$. Each integer contributes at most $\log V(q)\le2\log X+o(1)$, since the distinct counted primes divide $V(q)$. Dividing gives a lower density of at least $\sum_{a\in A}(1-2^{-d(a)})/(4M)$ for the eliminated orders in $A$.

Take either all residues modulo four, or just zero and three. In either case the conditional average of $2^{-d(a)}$ is
```math
\prod_{p\in P}\left(1-\frac{p-1}{2p^2}\right).
```
This tends to zero as $P$ exhausts the primes one modulo four, by divergence of their reciprocal sum. Taking the lower limit in $X$ for each fixed $P$ before enlarging $P$ gives the claimed lower density $1/8$ in the unrestricted residues.

In the other two residues, Bruck and Ryser require the order of any plane to be a sum of two squares. Such integers have density zero. Indeed a prime congruent to three modulo four cannot divide a sum of two squares exactly once, by reducing modulo that prime. For a finite set of those primes the proportion avoiding exact single divisibility is the product of $1-(p-1)/p^2$, tending to zero as the set grows. Thus the other two residues add density $1/2$ to the exclusion, giving $5/8$ overall.

For the Erdős–Larson conjecture, the point set extracted from a putative design need not have any transitive ambient group. Even the positive-density exclusion of transitive orders allows a remaining set with bounded gaps.
