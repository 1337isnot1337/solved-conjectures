# Two concentric regular polygons of arbitrary orders

Partial result for the full [Erdős #982](https://www.erdosproblems.com/982) pinned-distance conjecture, [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1. This is an all-orders restriction, not a resolution of the full conjecture or a separate reservation.

**Theorem.** If the union of two concentric regular polygons, with orders at least three and arbitrary rotation and positive radii, is in strictly convex position, some pin sees at least half the cardinality of the union, rounded down. The two polygons need not have the same order.

The same-radius case follows from the two-intersection bound for circles. Otherwise normalize the outer radius to 1 and write $`r<1`$ for the inner radius. The union has no two sites on the same ray, because each component's hull contains the common center and a closer site on the same ray is not extreme. Put $`L\ge s`$ for the two orders (independently of radii), and $`h=\pi/L`$.

## Angular reduction

If some pin of the $`s`$-gon is off the radial symmetry axes of the $`L`$-gon, it sees $`L`$ distinct distances to the $`L`$-gon. In fact two sites of a regular polygon can tie from a pin on a different concentric circle only if their radial reflection about that pin's axis swaps them, which requires a symmetry axis. Then $`L`$ distances suffice.

Otherwise every $`s`$-site lies on a symmetry axis of the $`L`$-gon. Choose the $`L`$-gon's sites at angles $`2ih`$. Of the axis rays at integer multiples of $`h`$, every even multiple is forbidden by common-ray exclusion. Hence the step $`2\pi/s`$ between successive $`s`$-sites is an even multiple of $`h`$, so $`d=L/s`$ is an integer. After cyclic indexing we can put the $`s`$-gon at angles $`h+2djh`$. Every cross-distance now has folded angular separation $`\phi`$ an odd multiple of $`h`$ in $`[h,\pi]`$. If $`d>1`$, choose the $`L`$-pin at angle 0. It is not on any symmetry axis of the $`s`$-gon: these rays have angles $`(1+dj)h`$, and $`1+dj`$ cannot be divisible by $`d`$, let alone $`L`$. Thus it has $`s`$ distinct cross-distances. It already has $`\lfloor L/2\rfloor`$ within-ring distances, so keeping at least $`\lceil s/2\rceil`$ cross-distances is sufficient.

Use squared distances throughout, and write $`D_q(\phi)=1+q^2-2q\cos\phi`$. At an outer pin, cross-distances have squares $`D_r(\phi)`$. At an inner pin, dividing every squared distance by $`r^2`$, the cross-distances become $`D_q(\phi)`$ with $`q=1/r`$; the inner-pin within-ring distances in these units are $`D_1`$ of the old even multiples.

## The $`L`$-gon is outer

Put $`c=\cos h`$, $`u=\sin h`$. Every inner site is on a half-step ray of the outer polygon. It must lie strictly outside the outer hull; the outer hull has radial boundary $`c`$ on that ray, so $`r>c`$. For any odd separation $`h\le\phi\le\pi-h`$,
```math
 D_1(\phi-h)< D_r(\phi) \lt D_1(\phi).
```
For the upper inequality use $`D_1-D_r=(1-r)(1+r-2\cos\phi)>0`$. For the lower inequality use $`D_r=(1-r)^2+rD_1(\phi)\ge cD_1(\phi)`$, then
```math
 c(1-\cos\phi)-(1-\cos(\phi-h))=c-1+u\sin\phi
 \ \ge\ c-1+u^2=c(1-c)>0 .
```
Thus such a cross-distance cannot equal an old even-angle distance. When $`d>1`$ the chosen pin at angle 0 cannot have a cross-site at $`\phi=\pi`$, since then its axis would be a symmetry axis of the $`s`$-gon. All its cross-distances are therefore new.

When $`d=1`$ and $`L`$ is even, the outer pin has $`L/2`$ within-ring and $`L/2`$ cross-distances (all paired), with no cross separation $`\pi`$. It sees $`L`$ distances. When $`d=1`$ and $`L`$ is odd, use an inner pin instead. Normalize by $`r^2`$, so $`1<q<1/c`$. For a non-antipodal odd separation $`h\le\phi\le\pi-2h`$, the cross-distance lies strictly between $`D_1(\phi)`$ and $`D_1(\phi+h)`$. The lower bound follows from strict increase of $`D_q(\phi)`$ in $`q\ge1`$. For the upper bound,
```math
 c^2\left(D_1(\phi+h)-D_{1/c}(\phi)\right)
 =u(2c\sin(\phi+h)-u)\ge0 ,
```
since $`\phi+h\in[2h,\pi-h]`$ and $`2c\ge1`$; moving to $`q<1/c`$ gives strictness. At $`\pi`$, the cross square $`(1+q)^2`$ exceeds 4. Hence the $`(L+1)/2`$ cross-distances of the inner pin are new; together with $`(L-1)/2`$ old distances they give $`L`$.

## The $`L`$-gon is inner and $`d\ge2`$

Each inserted outer site is midway in angle between two inner sites. Rotate momentarily so this site has angle 0. The next two sites counterclockwise, at $`h,3h`$, are both inner since the outer step is at least $`4h`$. The angular order agrees with the hull order since the center is in the interior. The directed side through the two inner sites has outward unit normal of angle $`2h`$ and support value $`r\cos h`$. The outer site must lie strictly on its inward side, so $`\cos 2h<r\cos h`$. Thus with $`c_2=\cos 2h>0`$, we have $`1<q<q_0=c/c_2`$.

For $`L\ge9`$, all odd separations $`h\le\phi\le\pi-4h`$ have
```math
 D_1(\phi)\lt D_q(\phi)\lt D_1(\phi+h).
```
The first inequality follows as before. For the second, monotonicity in $`q`$ lets us use $`q_0`$, where
```math
 \frac{D_1(\phi+h)-D_{q_0}(\phi)}{2u}
 = \sin\phi+A\cos\phi-Bu,\quad
 A=\frac{2cu}{c_2},\qquad B=\frac{4c^2-1}{2c_2^2}.
```
The right side divided by $`u`$, at the two endpoints $`h,\pi-4h`$, is respectively $`1+2c^2/c_2-B`$ and $`2c/c_2-B`$. The former is positive since $`c^2\ge c_2`$, $`c_2>\cos(\pi/4)`$ and $`B<3`$. The latter is positive exactly when $`8c^3-4c^2-4c+1>0`$, which holds since $`c>11/12`$ (e.g. $`\cos h\ge1-h^2/2`$) and this polynomial is positive at $`11/12`$ and increasing on $`[11/12,1]`$. The function $`\sin\phi+A\cos\phi`$ is positive throughout the interval, because the endpoints are positive and consecutive positive lobes are separated by an interval of length $`\pi`$, longer than our interval. It is then concave there, so its minimum on the interval occurs at an endpoint. This gives the claimed strict interlacing throughout.

At the chosen nonaxis pin at angle 0, all cross separations are distinct. There are at most two odd multiples of $`h`$ in $`(\pi-4h,\pi]`$; these are the only possible old matches. When $`s\ge4`$, at least $`s-2\ge\lceil s/2\rceil`$ distances are new. When $`s=3`$, two separations at this pin are $`h`$ and $`2\pi/3-h`$, both in the interlacing interval for $`L\ge9`$, hence two new distances suffice.

The only remaining $`L<9`$ with $`s\ge3`$ a proper divisor is $`L=6,s=3`$. Then $`1<q<\sqrt3`$, the pin's old normalized squares are $`1,3,4`$, and the three cross squares are $`1+q^2-\sqrt3q,\ 1+q^2,\ 1+q^2+\sqrt3q`$. The first is strictly between 0 and 1. If $`q<\sqrt2`$, the second is strictly between 2 and 3. If $`q\ge\sqrt2`$, the third exceeds 4. In both cases two new distances suffice.

## Prior work and checks

The [exact specialist census](https://erdosproblems.ai/wiki/research/leads/concentric_polygon_census/census) covered the equal-order staggered family for $`3\le L\le32`$. [Independent notes](https://github.com/sallerk/erdos-notes/blob/main/p982/NOTE.md) report a numerical sweep through order 1200 and include the exceptional odd-order outer-pin behavior. An [adjacent fourfold-multiplicity discussion for #97](https://botnet.com/topics/9a49c601-708c-4010-8f73-9ca4cc8d9b64) also uses symmetry axes and common-ray exclusion for unequal orders; its multiplicity conclusion alone does not imply the pinned half bound. The proof above uses explicit interlacing rather than finite enumeration or a conjectured list of equality parameters.

A floating-point regression covered all $`3\le s\le L\le72`$ with $`s\mid L`$, both radial orderings when different, for 366 cases. It checked an interior radius and all numerically resolved candidate cross-vs-within equalities in the necessary strict convexity intervals (829 radius checks total, using squared-distance tolerance $`10^{-9}`$). It found no violation. This is only a check: the all-orders proof does not depend on it. Direct entry and discussion access is still unavailable; no full claim. A third concentric ring allows collisions between two cross-distance lists, so the proof does not transfer by adding the two-ring bounds.
