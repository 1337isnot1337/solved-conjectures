# A sufficient spacing condition on two rulers

This is a conditional reduction for the [four-dimensional question](README.md). It needs only a lower bound on consecutive gaps on **one** of two rulers. We have no construction meeting all the hypotheses.

## Statement

Consider two finite lists of increasing real marks. For integers $`k`$ tending to infinity suppose the following hold.

1. There are $`k+o(k)`$ marks in total. Each list has span at most $`(1/2+o(1))k^2`$.
2. All positive differences taken within either list, pooled with multiplicity across the two lists, are at least one apart from each other.
3. In the second list consecutive marks are at least $`0.713k`$ apart.

**Proposition.** If such lists exist along an unbounded sequence, there are arbitrarily large $`n`$ for which $`n`$ points in $`\mathbb R^4`$ have diameter below $`0.999n^2`$ and all lengths of distinct unordered pairs differ by more than one.

For integer marks the first two hypotheses alone are familiar from [difference triangle sets](https://mathworld.wolfram.com/DifferenceTriangleSet.html). For instance one can cut a [Singer ruler](https://doi.org/10.1090/S0002-9947-1938-1501951-4) with $`k`$ marks and period $`k^2-k+1`$ at the halfway point. That argument gives no such minimum gap on its second half. The spacing bound in [the constant-step note](spacing.md) has a simple counterpart here. If the last hypothesis used $`\gamma k`$, then necessarily $`\gamma\le 3/4`$, since the second list has $`(1/2+o(1))k`$ marks as shown below, and its consecutive gaps are themselves one apart. Their sum is at least $`(\gamma/2+1/8+o(1))k^2`$.

The construction adapts [Tripodo's two arcs](sources.md) to a single row at a time. Rotating the displacement of the first arc gives exact addition of the two parameters in a cosine. A small change of radius **and** angular speed on the second arc then corrects its internal distances. The size of the correction matters in physical units even in the limit.

## Uniformity and deletion

Translate the lists separately to start at zero. Their measures putting mass $`1/k`$ per mark after division of the coordinates by $`k^2`$ each tend to Lebesgue measure on $`[0,1/2]`$.

To see this, split each scaled interval into a fixed number of equal cells of limiting lengths $`l_i`$, using a common containing interval of length $`1/2+o(1)`$ for each list. Thus $`\sum_i l_i=1`$. Pass to a subsequence along which all counts divided by $`k`$ have limits $`x_i`$. Choose $`H\to\infty`$ with $`H=o(k)`$ and count the differences between marks in each cell at index distances one through $`\lfloor H x_i/l_i\rfloor`$. Cells with zero limiting count contribute nothing. With $`S=\sum_i x_i^2/l_i`$, there are $`(S+o(1))kH`$ differences. Their sum in the original units is at least $`(S^2+o(1))k^2H^2/2`$ by separation. At index distance $`j`$ the sum in cell $`i`$ is at most $`j(l_i+o(1))k^2`$ by telescoping. This gives an upper bound $`(S+o(1))k^2H^2/2`$. Hence $`S\le1`$, with equality forced by Cauchy–Schwarz and $`\sum_i x_i=1`$. Thus $`x_i=l_i`$. Arbitrarily fine fixed grids now give the claim, uniformly for interval counts.

Write $`E=o(k)`$ for an upper bound on the absolute discrepancy between the first list's count in any half-open subinterval of its span and the length in original units divided by $`k`$. Take $`T=\sqrt{k(E+1)}`$. Delete the smaller endpoint of every difference at most $`T`$ in the first list. This removes $`O(T)=o(k)`$ marks by separation. Denote the remaining first marks by $`a_s`$ with ranks $`s`$ starting at zero, and the second marks by $`b_j`$. For a difference $`d`$ of first marks of rank difference $`r`$, uniformly,

```math
 \frac{r^2}{d}=\frac{d}{k^2}+o(1).
```

Indeed $`r/k=d/k^2+o(1)`$ and $`r/d\le 1/T`$. Use $`r\le d/k+E`$ before the deletions for the upper bound $`r^2/d\le r/k+E/T`$. The lower bound is $`2r/k-d/k^2`$ by completing the square.

## Coordinates and mixed lengths

Use the following rational constants. The [check program](check_rotation.py) certifies the inequalities below.

```math
\begin{aligned}
 R&=0.484,\quad P=0.589,\quad w=2.6,\quad h=0.596,\quad e=1.425,
 \\ A&=2.0712,\qquad B=-1.0738,\qquad C=P^2e^2/R\lt1.46,
 \\ R_k&=R+\frac{AC}{2k^2},\qquad w_k=w\left(1+\frac{BC}{2Rk^2}\right).
\end{aligned}
```

Set $`\phi_s=wa_s/k^2`$, $`\delta_s=wes/k^2`$, $`\theta_j=h+w_k b_j/k^2`$. Multiply all coordinates below by $`k^2`$.

```math
\begin{aligned}
 U_s &= (R\cos\phi_s,R\sin\phi_s,P(1-\cos\delta_s),-P\sin\delta_s),
 \\ V_j &= (0,0,P-R_k\cos\theta_j,R_k\sin\theta_j).
\end{aligned}
```

Exactly, the mixed lengths divided by $`k^2`$ are

```math
 F_k(\theta_j+\delta_s),\qquad
 F_k(x)=\sqrt{R^2+R_k^2+P^2-2PR_k\cos x}.
```

On $`[h,h+w/2]`$, the limiting function $`F`$ satisfies

```math
 0.5860\lt F(x)\lt 0.999,\qquad wF'(x)>0.703.
```

For the derivative it suffices to check both ends. The square of the derivative is a positive constant times $`(1-u^2)/(2R^2+P^2-2PRu)`$ with $`u=\cos x`$. The superlevel sets are intervals by concavity after clearing the positive denominator. The function is increasing there. The strict bounds persist for $`F_k`$ on a fixed slightly larger interval for large $`k`$. Within a single row $`j`$ the physical gaps are at least $`0.703e>1.001`$. Between consecutive rows the argument increases, even from the last to the first entry, by at least

```math
 \frac{1}{k}\left(0.713 w_k-(1/2+o(1))we\right).
```

Since $`e/2=0.7125`$, the physical gaps here tend uniformly to infinity.

## Matching the within-list lengths

For any within-list difference $`d`$ put $`z=wd/(2k^2)`$. The common leading length $`2Rk^2\sin z`$ has derivative in $`d`$ bounded below by $`Rw\cos(w/4)-o(1)>1.0017`$, and $`2R\sin(w/4)\lt0.5859`$.

A first-list length has the expansion

```math
 k^2\sqrt{4R^2\sin^2 z+4P^2\sin^2(w e r/(2k^2))}
 =2Rk^2\sin z + C\frac{z^2}{\sin z}+o(1).
```

Indeed the extra squared length in physical units is $`P^2w^2e^2r^2+O(1)`$. The leading length is comparable to $`d>T`$, and $`r^2/d=O(1)`$. Rationalizing gives a bounded correction, so the denominator can then be replaced by $`4Rk^2\sin z`$ with vanishing error. Substituting the uniform rank estimate gives the formula. A second-list length is

```math
 2R_k k^2\sin(w_k d/(2k^2))
 =2R k^2\sin z+C(A\sin z+B z\cos z)+O(k^{-2}).
```

For $`0\le z\le0.65`$, using the continuous extension at zero,

```math
 \left|A\sin z+Bz\cos z-\frac{z^2}{\sin z}\right|\lt0.0005 .
```

The program multiplies the expression by $`\sin z/z>0.9`$ and uses the degree-15 Taylor polynomial of $`A(1-\cos(2z))/(2z)+B\sin(2z)/2-z`$. The first omitted terms bound the two alternating tails. It checks the polynomial at 2,048 interval midpoints, adding the half-width times an upper bound on the absolute derivative from the coefficients. This certifies the entire interval. By continuity the strict estimate extends a little beyond its right endpoint.

Consequently every within-list length is within $`1.46\cdot 0.0005+o(1)`$ of the common profile $`2Rk^2\sin z+C z^2/\sin z`$. The last term has bounded derivative in $`z`$ and hence contributes $`O(k^{-2})`$ to the derivative in $`d`$. The gap between two profile values is therefore at least $`1.0017-o(1)`$, leaving more than one after both errors. These lengths are below $`0.5859k^2`$ eventually. The uniform strict margins for the mixed lengths separate the classes and give the claimed diameter since $`n/k\to1`$.

## Checks and scope

Run `python3 -I -B check_rotation.py` in this directory. Its assertions use rational arithmetic and alternating Taylor bounds. They verify scalar inequalities only. Neither the program nor the argument establishes the existence of the two lists in the proposition. The proof includes pairs sharing an endpoint. It uses no fifth coordinate, no formal verification and no independent review.
