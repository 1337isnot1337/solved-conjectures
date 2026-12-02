# Circular cluster blocks require substantial reuse between opposite branches

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The preceding cross-block analysis treated each partner group separately. This note asks how much pooling would be needed if the two directions of a circular offset share labels.

Let $`N\ge5`$, $`m\ge3`$, and suppose a no-isosceles planar set consists of disjoint $`m`$-point groups $`A_0,\ldots,A_{N-1}`$, with $`A_i`$ in the $`\rho`$-ball about vertex $`w_i`$ of a regular $`N`$-gon on the unit circle. Assume $`0<\rho\le 1/(10N^2)`$. Put $`n=Nm`$, $`\sigma=\Delta-(n-1)`$, and $`J=\lfloor (N-1)/2\rfloor`$, where $`\Delta`$ is the number of distinct distances. For $`1\le k\le J`$, let $`L^+_{ik},L^-_{ik}`$ be the two cross palettes from $`A_i`$ to $`A_{i+k},A_{i-k}`$, with indices modulo $`N`$.

**Proposition.** For every $`i`$,
```math
 \sigma\ge J-1,\qquad
 \sum_{k=1}^J |L^+_{ik}\cap L^-_{ik}|
 \ge mJ-\sigma-O\bigl(m(N\rho^{1/3}+1)\bigr).
```
In particular, if $`N\to\infty`$ and $`\sigma=o(n)`$, the average intersection of the two branch palettes is at least $`(1-o(1))m`$. More precisely, all but $`o(N)`$ paired offsets at each site have intersection at least $`(1-o(1))m`$. This rules out near-floor palettes which dedicate disjoint sets of labels to the two directions, even without the exact Latin matching hypothesis.

## 1. Low-slack partners lie in a single thin strip

In this section no polygon is needed. Let $`A,B`$ be two $`m`$-point groups of diameters $`r,s>0`$ and centroids $`a,b`$. The row and column distances are individually distinct. If the cross palette has $`m(1+\epsilon)`$ entries including when $`\epsilon=0`$, and its squared range is $`D`$, the [near-saturated block argument](near-saturated-cross-blocks.md) gives
```math
 \mathop{\mathrm{osc}}_{p\in A}|p-b|^2\le \epsilon D,\qquad
 (1-2\epsilon)D\le 4rs .
```
For a diameter pair $`p,p'\in A`$, put $`v=(p-p')/r`$. Expanding the difference of $`|p-b|^2`$ and $`|p'-b|^2`$ around $`a`$ shows
```math
 |(b-a)\cdot v|\le r/2+\epsilon D/(2r).
```
Indeed the difference of the two squared radii about $`a`$ has absolute value at most $`r^2`$. Thus for any $`0<t\le1/4`$, if $`\epsilon\le1/2-t`$, the centroid $`b`$ lies in a strip around the line through $`a`$ perpendicular to $`v`$, of half-width at most $`r/2+s/(2t)`$.

In the polygon setting $`r,s\le2\rho`$, and the target vertex $`w_j`$ differs from the centroid $`a_j`$ of $`A_j`$ by at most $`\rho`$. Hence for a fixed $`i`$, all partners $`j\ne i`$ whose palette from $`A_i`$ has at most $`(3/2-t)m`$ entries lie in a single strip of half-width $`O(\rho/t)`$. Its intersection with the unit circle consists of at most two arcs with total angular length $`O(\sqrt{\rho/t})`$ when $`\rho/t`$ is small. To see the length bound, on a monotone half-circle let the angular endpoints be $`u\le v`$ in $`[0,\pi]`$; their cosine difference is $`2\sin((u+v)/2)\sin((v-u)/2)\ge 2\sin^2((v-u)/2)`$. This also covers a tangent strip, for which the square-root dependence is necessary. Equal angular spacing bounds the number of partner vertices by $`O(1+N\sqrt{\rho/t})`$.

## 2. Add the paired bins without double counting

For fixed $`i`$ the exact distances at offset $`k`$ differ from $`2\sin(\pi k/N)`$ by at most $`2\rho`$; internal distances are at most $`2\rho`$. The gaps of the center distances between consecutive offsets $`0,\ldots,\lfloor N/2\rfloor`$ are at least $`4/N^2`$, by the sine difference formula (the minimum for the even endpoint equals $`4\sin^2(\pi/(2N))`$). Thus different offset bins are disjoint, including the unpaired diameter bin when $`N`$ is even.

Set $`E_{ik}=|L^+_{ik}\cup L^-_{ik}|-2m`$. At every fixed point of $`A_i`$ the $`2m`$ distances to those partners are distinct, so $`E_{ik}\ge0`$. Counting the remaining $`m-1`$ internal labels at that point, and the extra $`m`$ labels at the unpaired diameter offset for even $`N`$, gives $`\sum_k E_{ik}\le\sigma`$. Unless one of the two partner sites is exceptional under Section 1,
```math
 |L^+_{ik}\cap L^-_{ik}|
 = |L^+_{ik}|+|L^-_{ik}|-(2m+E_{ik})
 \ge (1-2t)m-E_{ik}.
```
Sum over all nonexceptional offsets, using the nonnegative intersection on the others. Choosing $`t=\rho^{1/3}`$ yields the proposition's summed inequality; this choice satisfies $`t\le 1/4`$ under the stated assumptions. For the per-offset assertion use Markov's inequality on the nonnegative $`E_{ik}`$; at most $`o(N)`$ offsets have $`E_{ik}`$ greater than $`m\sqrt{\sigma/n}`$ if $`\sigma>0`$, and otherwise all have $`E_{ik}=0`$. The exceptional partner bound is also $`o(N)`$.

## 3. An exact obstruction even with unrestricted pooling

For fixed $`i`$, the centroid $`b_k`$ of $`A_{i+k}\cup A_{i-k}`$ is within $`\rho`$ of $`\cos(2\pi k/N)w_i`$. These comparison centers are pairwise at least $`2/N^2`$ apart: for consecutive $`k`$, the cosine difference is $`2\sin(\pi(2k+1)/N)\sin(\pi/N)\ge 2\sin^2(\pi/N)`$ throughout the allowed range. Hence the actual centroids are distinct. If $`E_{ik}=0`$, each pin in $`A_i`$ sees the entire pooled palette and has the same mean squared distance to that union. The centroid identity puts $`A_i`$ on a circle centered at $`b_k`$. If two offsets had zero excess, two circles with distinct centers would meet in at least $`m\ge3`$ distinct points, impossible. Thus at most one offset at each site is exactly saturated, and $`\sigma\ge\sum_k E_{ik}\ge J-1`$.

## Remaining gap

This is a conditional obstruction to a clustered proof model: it assumes equal populations and a regular site grid with $`\rho\ll N^{-2}`$. It does not show that genuine near-floor sets split into such groups. Even in this model the same label can serve both directions. The note gives a lower bound on how often this reuse must happen, not an upper bound contradicting it. To advance this route, control distances realized in both branches by using exact reflections or comparing shared labels at several different pins. Counting branch switches without controlling their realizations does not suffice.
