# Quadratic graphs on arbitrary dense point sets

This extends [the polynomial layer result](polynomial-layers.md) toward [Erdős 734](https://www.erdosproblems.com/734), [issue 780](https://github.com/1337isnot1337/solved-conjectures/issues/780). Every row may be incomplete. The conclusion identifies one system of curves which accounts for almost the entire design on the given points.

## Theorem

Fix $`\alpha,B>0`$ and an integer $`k\ge1`$. Take a field $`F`$ of order $`q`$, a set $`P\subseteq F^2`$ of $`v\ge\alpha q^2`$ points, and distinct $`a_1,\ldots,a_k\in F`$. Rows have constant first coordinate. In layer $`i`$ use the $`q^2`$ curves
```math
 L_{i,t,z}=\{(x,a_ix^2+tx+z):x\in F\},\qquad t,z\in F .
```
Partition all pairs of points of $`P`$ in distinct rows into at most $`Bq^2`$ cliques of size at least two. Each clique, called a block, must be a subset of some curve. Pairs within each row may be covered separately in any manner.

**For sufficiently large characteristic, some one layer has $`P\cap L`$ as a block for all but $`O(q)`$ of its curves $`L`$. In particular some size has multiplicity $`\Omega(v^{3/4})`$.** The thresholds and constants depend only on $`\alpha,B,k`$.

The multiplicity conclusion has the order of the classical random restriction upper bound. A single field representation is allowed when $`k=1`$. For larger $`k`$ the curves from different layers can intersect twice, and blocks cut from them need not lie in one representation. The unrestricted question about abstract designs remains open.

## 1. Almost all pairs use nearly full curve intersections

All limits in the proof are as the characteristic tends to infinity, with the fixed parameters above. Put $`\rho=v/q^2`$ and $`m=\rho q`$. Assign each block to one containing curve. Write $`s_D`$ for the size of block $`D`$ and $`n_L=|P\cap L|`$.

First,
```math
 I=\sum_D s_D\le vq+o(q^3).
```
Use the tangent marks in [Section 1 of the polynomial proof](polynomial-layers.md). Mark only actual incidences, leaving every missing point unmarked. The collision still holds, since having all four images marked already guarantees the two endpoints are present. The large-characteristic recurrence therefore still bounds the number of double marks for any two fixed ranks and layers by $`o(q^3)`$. At most $`vq`$ flags can carry any mark. On each curve the sum of ordered pair counts over assigned blocks is at most $`q(q-1)`$, so ranks beyond $`J`$ contribute at most $`Bq^2(1+q/\sqrt J)`$ incidences. Taking the limits in the same order gives the upper bound. We do not use the full-row lower bound on degrees.

Within each layer, counting incidences and pairs gives
```math
 \sum_L (n_L-m)^2\le qv.
```
Hence over all layers $`\sum_L|n_L-m|=O(q^{5/2})`$. On any curve $`L`$ the sum of the sizes of all its assigned blocks is not needed, but the sum of their **squares** is at most $`2q^2`$, by pair counting. Consequently
```math
 \sum_D s_D(s_D-m)_+\le
 (2q/\alpha)\sum_L|n_L-m|=O(q^{7/2}).
```
Indeed for $`s_D>m`$ we use $`s_D\le s_D^2/m`$ and $`s_D-m\le|n_L-m|`$.

On the other hand, the count of ordered pairs in different rows gives $`\sum_D s_D(s_D-1)=v^2-O(q^3)`$. Since $`mvq=v^2`$, the incidence upper bound now gives
```math
 \sum_D s_D |s_D-m|=o(q^4).
```
Indeed $`mI-\sum_Ds_D^2\le o(q^4)`$ and the negative part was just bounded.

On each curve choose a largest assigned block $`D_L`$, or the empty set if there is none. The other blocks have total incidence $`o(q^3)`$. To see this, blocks smaller than $`3m/4`$ already obey this bound by the last display. Curves with $`n_L>5m/4`$ number only $`O(q)`$ by the variance estimate and each supports only boundedly many blocks of size at least $`3m/4`$. On any remaining curve, two such blocks would intersect in more than one point. We also have
```math
 \sum_L |D_L|(n_L-|D_L|)
 \le q\sum_L|n_L-m|+\sum_D s_D|s_D-m|=o(q^4).                   \qquad (1)
```

## 2. A single layer at typical points

For each $`u=(x,b)\in P`$ define $`A_{i,u}(r)`$ to be one if the chosen block on the curve $`z=b+r(y-x)+a_i(y-x)^2`$ contains $`u`$, and zero otherwise. For a second point $`w=(y,z)`$ in a different row, put $`r_i=(z-b)/(y-x)-a_i(y-x)`$. We claim
```math
 \sum_{u\in P}\sum_{w=(y,z)\in P,\ y\ne x}
 \left|\sum_i A_{i,u}(r_i)-1\right|^2=o(q^4).                   \qquad (2)
```
Only $`o(q^4)`$ ordered pairs are covered by an unchosen block, by the incidence estimate and $`s_D\le q`$. For every other pair exactly one chosen block contains both points. Each extra term counted at $`u`$ comes from a chosen block omitting $`w`$ on its curve, and (1) bounds their total. All sums inside the absolute value are bounded in terms of $`k`$.

Write $`\mu_i=\mathbb E_r A_{i,u}(r)`$. At all but $`o(q^2)`$ points of $`P`$, divide the inner sum in (2) by $`q^2`$ and apply [the joint projection estimate](quadratic-projections.md) with $`C=\sum_i\mu_i-1`$ and $`f_i=A_{i,u}-\mu_i`$. It follows that
```math
 \left|\sum_i\mu_i-1\right|^2+\sum_i\mu_i(1-\mu_i)=o(1).
```
Thus one layer has $`\mu_i=1-o(1)`$ and every other layer has $`\mu_j=o(1)`$. At all but $`o(q^2)`$ points there are also only $`o(q)`$ incidences from unchosen blocks, by their total. Some single layer therefore has at least $`\alpha q^2/(2k)`$ points each belonging to only $`o(q)`$ blocks assigned to other layers.

## 3. Recovery on the given point set

Apply the [transversal stability proof](template-rigidity.md) to that layer, with the following explicit restriction. Keep its $`q^2`$ ambient lines, and count points and blocks only on $`P`$. All estimates for subsets carry over because the incidence and pair identities used for a subset hold in the ambient plane. Blocks in other layers intersect each line in at most two points. In the notation of that proof, take the initial set of good points from Section 2 above. In counting omissions, use only points of $`P`$, including in the definitions of $`Z`$ and $`R`$. The charged pairs and the partners from the good set always lie in $`P`$, so they still have unique coverage. Each line has at most $`q`$ available partners per point. The proof therefore gives $`O(q)`$ exceptional lines and $`O(q)`$ further missed incidences on $`P`$. On every other line the fragment is all of $`P\cap L`$.

Finally, the variance bound shows that at least $`3q^2/4`$ lines in this layer have $`|n_L-m|\le2\sqrt q`$. For large $`q`$ their intersections have at least two points and are distinct. All but $`O(q)`$ of them are blocks, and they occupy at most $`4\sqrt q+1`$ integer sizes. This proves the stated multiplicity bound.

[Proof audit and finite checks](quadratic-audit.md). No Lean verification.
