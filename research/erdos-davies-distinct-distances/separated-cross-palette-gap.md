# A fixed cross-palette gap for two separated cells

**Partial theorem** for the [Erdős–Davies distinct-distances conjecture, #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Unlike the preceding [dimer obstruction](cross-palette-dimer-obstruction.md), this also rules out the diameter-scale empirical-collapse alternative. It does not solve the full planar conjecture.

There exist absolute constants $`c,\lambda>0`$ and $`m_0`$ such that the following holds. Let $`A,B`$ be disjoint $`m`$-point planar sets with $`m\ge m_0`$ and with distinct distances in every cross row and column. Write $`r,s`$ for the diameters and $`L`$ for the distance between the centroids. If $`(r+s)/L\le\lambda`$, then the full cross palette satisfies
```math
 |\Delta(A,B)|\ \ge (1+c)m .
```
No hypothesis on the internal distances, effective diameters, or relative sizes $`r/s`$ is needed. The proof below establishes existence of uniform constants by contradiction.

## 1. Two pins at the full diameter invert a narrow squared-distance range

Suppose the claimed gap fails. There is a sequence with $`m\to\infty`$, $`(r+s)/L\to0`$, and exact palette size $`m+K`$ with $`K=o(m)`$. Let $`e`$ be the direction from the centroid of $`A`$ to that of $`B`$. The [pinned mean estimate](near-saturated-cross-blocks.md#1-the-range-shrinks-to-the-product-of-the-diameters) puts every point of $`A`$, relative to its centroid, in a longitudinal band of width $`o(r)`$.

Choose $`p_-,p_+\in A`$ at separation $`r`$, put $`f=(p_+-p_-)/r`$, and take their midpoint $`p_0`$ as origin. We have $`e\cdot f=o(1)`$. Choose a unit vector $`g`$ perpendicular to $`f`$, with $`g\cdot e>0`$. Any $`q\in B`$ has coordinates $`(x_q,y_q)`$ in directions $`f,g`$ about $`p_0`$ satisfying $`|x_q|\le O(L)`$ and $`y_q\ge L/2`$ for all large members of the sequence. These bounds use $`|p_0-a|\le r`$, $`|q-b|\le s`$, and $`g\cdot e=1-o(1)`$.

Let $`I`$ be any interval of squared lengths of width $`D`$. For the points $`q`$ of $`B`$ whose squared distances to both $`p_-`$ and $`p_+`$ lie in $`I`$, subtraction of those two squared distances gives $`-2rx_q`$ (depending on the order of subtraction), and their average gives $`x_q^2+y_q^2+r^2/4`$. In particular for two qualifying points $`q,q'`$,
```math
 |x_q-x_{q'}|\le D/r,\qquad
 |y_q-y_{q'}|
 \le \frac{D+|x_q-x_{q'}|\,|x_q+x_{q'}|}{y_q+y_{q'}}
 \ll D/r .
```
Thus every such two-pin inverse set has diameter $`O(D/r)`$, with an absolute constant. The second coordinate estimate uses the points being on the same, distant side of the line through the two pins in the $`(x,y)`$ frame. There is no requirement $`s\ll r`$; this is crucial when the cell diameters are unbalanced.

## 2. Asymmetric trimming makes the narrow range too narrow

The [collapse conclusion after excluding dimers](cross-palette-dimer-obstruction.md#2-an-internally-transverse-dimer-pair-is-impossible) says the diameter-normalized empirical law of $`A`$ converges to a point mass at its centroid. It gives a subset $`A'\subset A`$ of size $`a'=m-o(m)`$ and diameter $`r'=o(r)`$ by choosing a shrinking centered disk containing $`1-o(1)`$ of the mass. We do not impose the same deletion fraction on $`B`$.

Take $`B'\subset B`$ of size $`b'=\lfloor 9m/10\rfloor`$ with **minimum diameter** $`s'`$ among subsets of that size. In particular $`s'>0`$ for all large $`m`$. Let $`P'`$ be the exact squared cross palette for $`A'\times B'`$ and let $`D'`$ be its range. The set has at least $`a'`$ labels by any column, so
```math
 |P\setminus P'|\le m+K-a'=o(m),
```
where $`P`$ is the full original squared cross palette. This conclusion uses the larger subcell size $`a'`$, despite only keeping 90 percent of the points in $`B'`$.

On the other hand $`D'\ll r's'`$. To verify this with unequal subcell populations, the means of the rows of size $`b'`$ have oscillation at most $`(|P'|-b')D'/b'`$, and the means of the columns of size $`a'`$ have oscillation at most $`(|P'|-a')D'/a'`$. To see the first inequality, each row uses each of its $`b'`$ labels once, so subtract from the sum of the full palette and compare the two equally sized missing lists; the column proof is identical. Recenter the two subcells separately. The squared-distance formula is the sum of a row-only term and a column-only term plus $`-2u\cdot v`$, where $`u,v`$ are centered subcell coordinates. The row and column mean oscillations bound the respective row-only and column-only terms, because both mixed averages vanish. Thus
```math
 D'\le
 \left(\frac{|P'|-b'}{b'}+\frac{|P'|-a'}{a'}\right)D'+4r's'.
```
The parenthesized sum is at most $`1/9+o(1)`$ since $`|P'|\le m+K`$. Absorb it to obtain the asserted range, at the product of the subcell diameters.

Finally return to the two diameter pins of the **original** $`A`$, whether or not either is in $`A'`$. At each such pin the exact squared distances to $`B`$ are distinct, so all but $`|P\setminus P'|=o(m)`$ points of $`B`$ have squared length in $`P'`$ to that pin. At least $`m-o(m)`$ points therefore qualify at both pins. By step 1 they lie in a set of diameter
```math
 O(D'/r)=O\big((r'/r)s'\big)=o(s').
```
There are more than $`b'`$ of them, contradicting the minimality of $`s'`$. This rules out any failing sequence: if no absolute $`c,\lambda,m_0`$ existed, taking both $`c,\lambda`$ to $`1/j`$ and $`m_0=j`$ would produce exactly such a sequence.

## Scope

This resolves the local separated near-saturation problem left open by the dimer analysis. The asymmetric populations are essential to the argument: the larger remaining side controls how many exact labels are lost, while the smaller receiver population supplies the minimal-diameter contradiction. The theorem does not rely on a tail regularity assumption and applies even if successive radial quantiles decay at arbitrarily different rates.

A globally near-floor point set has nearly common whole-set pinned palettes, but that does not imply that two individual separated equal-size cells use only $`m+o(m)`$ full cross labels. The [coarse shared-palette extraction](coarse-structure-shared-palettes.md) still provides only partial $`O(m)`$ palettes, which need not be near saturation. The general conjecture remains open.
