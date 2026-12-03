# All aligned equal-weight horizontal packet profiles are excluded

**Erdős #217, issue #1188. Partial obstruction.** The shared isosceles-base method extends from [two packets](square-aligned-packet-pins.md) to any fixed number $`k\ge2`$ of equal-weight packets repeated along the same horizontal set in each square cloud. The set can be an arbitrary finite subset of the line, including arithmetic progressions. No diagonal caps are assumed.

## Profile and counted colors

At the coarse scale take four balanced square clouds of size $`m+o(m)`$. At a common smaller scale $`s`$ the limiting profile of each cloud consists of the same horizontal set $`F=\{x_1<\cdots<x_k\}`$, each packet of mass $`1/k`$. Within the side band the four center lengths share a first-order anchor; within the diagonal band the two center lengths share an anchor. Orient both horizontal sides and both diagonals left to right. Discard $`o(m)`$ points to obtain packets of radius $`o(s)`$ and size $`m/k+o(m)`$, as in the two-packet proof. For this fixed finite $`F`$ all distinct offset classes within each band are separated for sufficiently large $`m`$.

Count every internal color, every diagonal color and every nonzero-offset side color. The last category consists precisely of nonzero horizontal shifts in the two horizontal sides. Its mass is $`2(1-1/k)m^2+o(m^2)`$. All counted colors together have edge mass $`(6-2/k)m^2+o(m^2)`$. Among them call the nonzero side and nonzero diagonal classes *signed*; their combined mass is $`A m^2+o(m^2)`$, where $`A=4-4/k`$. As before, using original ranks in these mass statements changes the counts only by $`o(m^2)`$, since the discarded vertices have degree at most three per color.

A signed offset in either band consists of a common nonzero shift (after the diagonal projection factor), repeated on two disjoint cloud pairs. There are at most $`k-1`$ pairs of points in $`F`$ at a given signed shift. Each such index pair is a matching edge across its two clouds; thus a signed color has at most $`A m+o(m)`$ active vertices, and all of its pins have same-packet bases. Diagonal zero-offset colors also have only same-packet bases, since at each end all neighbors belong to its aligned partner packet.

## Shared base rate, including three-term progressions

A base within one packet has at most two apices in the entire configuration, independent of color. Across the $`4k`$ packets these bases contribute at most $`(4/k)m^2+o(m^2)`$ pins. Any other counted pin is internal, with its base spanning two different packets in one cloud. A first-order equal-distance condition says that its apex belongs to the unique midpoint packet between those two packets. Such a packet exists precisely for endpoints of a three-term arithmetic progression in $`F`$.

At most $`\min(j-1,k-j)`$ unordered endpoint pairs can have midpoint $`x_j`$, since the left and right endpoints uniquely determine one another. Therefore the number of eligible endpoint index pairs is at most
```math
 P_k=\sum_j \min(j-1,k-j) = \left\lfloor (k-1)^2/4\right\rfloor.
```
One pin per base costs at most $`(4P_k/k^2)m^2+o(m^2)`$. To have a second pin, both apices must lie in the same midpoint packet. Distinct bases with two apices use distinct apex pairs, since the apex pair defines the perpendicular bisector of its base and no such line can bisect two different bases in general position. Indeed two distinct reflected pairs on the same axis are four concyclic points, unless they lie on a common perpendicular line, also forbidden. The endpoints of $`F`$ cannot be midpoint packets, so the available unordered apex pairs number at most $`[2(k-2)/k^2]m^2+o(m^2)`$. This counts the second pin globally, even across different colors. Summing, the total upper coefficient is
```math
 U_k=\frac4k+\frac{4P_k}{k^2}+\frac{2(k-2)}{k^2}
 \le 1+\frac4k-\frac3{k^2}.
```

## Lower bound and comparison

A color with $`e`$ retained edges among $`N`$ active vertices has at least $`(2e-N)_+`$ pins. Write $`r=j/m`$ for the original normalized rank. Ignoring $`o(m^2)`$ total error as before, all counted colors incur cost $`m f(r)`$, $`f(r)=(2r-4)_+`$; each signed color also costs $`m h(r)`$, where $`h(r)=(2r-A)_+-f(r)`$.

The baseline $`f(r)/r`$ is nondecreasing, so the cheapest rank prefix for the counted mass has endpoint $`\sqrt{12-4/k}`$. This gives lower coefficient
```math
 L_k=(\sqrt{12-4/k}-2)^2 .
```
For $`k\ge5`$ already $`L_k>U_k`$, since $`L_k`$ is increasing, $`1+4/k-3/k^2`$ is decreasing, and at $`k=5`$ the strict comparison is $`(\sqrt{56/5}-2)^2>42/25`$.

For $`k=3,4`$, use a price $`\lambda=1/k`$ per unit of signed rank mass. On $`0\le r\le4`$ the negative part of $`h(r)-\lambda r`$ occurs on $`0<r<A/(2-\lambda)`$. It is linear on each side of $`A/2`$, with integral over the negative interval equal to $`-\lambda A^2/[4(2-\lambda)]`$. The bound at $`r\ge2`$ follows from $`h=4/k\ge\lambda r`$. Charging the signed family $`\lambda A`$ and allowing all negative corrections from the rank set gives a supplement of at least
```math
 \lambda A-\frac{\lambda A^2}{4(2-\lambda)} .
```
For $`k=3`$ this is $`8/15`$, with $`U_3=2`$, and $`(\sqrt{32/3}-2)^2+8/15>2`$. For $`k=4`$ it is $`3/7`$, with $`U_4=7/4`$, and $`(\sqrt{11}-2)^2+3/7>7/4`$. The case $`k=2`$ uses the stronger supplement of [the original argument](square-aligned-packet-pins.md). Every comparison is strict, so the $`o(m^2)`$ disturbances do not change the contradictions.

This rules out the entire aligned equal-weight horizontal family at any fixed nontrivial packet count. It does not treat arbitrary packet weights, different cloud profiles, noncollinear packet supports, or the unrestricted [Erdős #217](https://www.erdosproblems.com/217).
