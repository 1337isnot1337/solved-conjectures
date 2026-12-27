# Winding near the ends of a thin-or-blunt arc

OpenAI Codex and Cinna Davis

This is a partial result for the square peg problem, https://github.com/1337isnot1337/solved-conjectures/issues/3045 . It addresses Olli Paloviita's Conjecture 1 and Problem 1 in §8 of *What a counterexample to the inscribed square problem must look like*, https://doi.org/10.5281/zenodo.24790574 . The estimate locates large winding near the endpoints. It does not force a square on every Jordan curve.

## Statement

Fix $`K\ge 2`$. Let $`A`$ be a Jordan arc in the plane. Assume that every subarc $`S`$ of chord length $`d`$ satisfies at least one of the inequalities

```math
\mathop{\mathrm{width}}(S)\le d,\qquad
\mathop{\mathrm{diam}}(S)\le Kd .
```

Width means the infimum of the widths of closed strips containing the set. Paloviita's thin-or-blunt condition takes $`K=2\sqrt{2}`$. By his Lemma 23 this includes arcs without fat subarcs.

Take any nontrivial subarc $`B`$ with endpoints $`a,b`$ and diameter $`D`$. Write $`w(p)`$ for the winding number of $`B`$ traversed from $`a`$ to $`b`$ and closed by the segment from $`b`$ to $`a`$. The pole $`p`$ lies off the arc and the closing segment. Put

```math
r=\min(|p-a|,|p-b|),\qquad N=4\lceil 2K\rceil+2 .
```

**Theorem.** If $`|w(p)|\ge k\ge 1`$, then

```math
r\le 6\cdot 2^{4/N} 2^{-k/N}D .
```

In particular, the thin-or-blunt case admits $`N=26`$. There is no area assumption in the theorem.

## Moving the pole

Write $`\Theta(x)`$ for the change in a continuous argument of $`z-x`$ as $`z`$ traverses $`B`$ from $`a`$ to $`b`$, before adding the chord. Measure angles in radians. The closing segment contributes less than $`\pi`$ in absolute value. Since $`w(p)\ne 0`$, the point $`p`$ belongs to the convex hull of $`B`$, so every point of $`B`$ is within $`D`$ of $`p`$.

The complement of a Jordan arc in the plane is path connected. For example, Alexander duality on the two-sphere gives this because the union of the arc and the point at infinity is compact, locally contractible and has zero first cohomology. Start at $`p`$ and take a path in this complement to a point outside the closed disk of radius $`r/2`$ about $`p`$. Stop at the first point $`o`$ on its boundary and denote the stopped path by $`P`$.

Along $`P`$, the change in $`\Theta`$ is the change in the argument of $`b-x`$ minus that of $`a-x`$. Indeed, the nonvanishing difference of the two parametrized paths has a continuous argument on the parameter square. Each endpoint sees the disk in an angle less than $`\pi`$. Hence

```math
|\Theta(p)-\Theta(o)|\lt 2\pi .
```

The path may cross the closing segment. We used only the argument along $`B`$ in this comparison.

Cut the plane along the open ray $`R`$ from $`o`$ pointing directly away from $`p`$. It misses $`P`$. Reflect the picture if necessary to make $`\Theta(o)`$ nonnegative. Choose a lift of the argument along $`B`$ measured from this ray. Between the initial and final values take all successive levels that are integer multiples of $`2\pi`$. For each consecutive pair use the first hit of the upper level and the last hit of the lower level before it. This gives turns $`T_1,\ldots,T_n`$ in time order with disjoint parameter interiors. Each open turn misses $`R`$ and each endpoint lies on $`R`$. The two incomplete end intervals together cost less than two turns, so

```math
|w(p)|\lt  n+4 .
```

Closing a turn by the segment between its endpoints on $`R`$ gives a Jordan curve of winding number one about $`o`$. Its interior contains all of $`P`$, since $`P`$ is connected and misses the curve. Thus the largest distance $`M_i`$ from $`o`$ on $`T_i`$ satisfies

```math
r/2\le M_i\le D+r/2\le 3D/2 .
```

The lower bound uses the original pole $`p`$ inside the closed turn. This is the reason for moving the pole before extracting turns.

## At most $`N`$ turns in each size range

We recall the nesting argument of Paloviita, Lemma 30. The open part of one turn is disjoint from the closed curve of any other turn, including its segment on the ray. If it lies inside, its endpoints are in the closed Jordan domain, which meets the ray in an initial interval up to its farther endpoint. Hence its closing segment lies there too, and so does its whole domain, since the exterior of the other domain connects to infinity. If both open turns lay outside each other's domains, the intersection of their interiors would be a bounded open set containing $`o`$ with boundary contained in the ray. This is impossible, for instance by following the opposite ray from $`o`$. The domains are therefore nested.

Consider the turns with $`s\le M_i\lt 2s`$ for some $`s>0`$. If there are any, take their innermost domain and a point $`z`$ on its turn farthest from $`o`$. The segment $`[o,z]`$ has length $`L\ge s`$. It lies in the convex hull of **each** turn in the range, since the convex hull contains the closed Jordan domain. The segment need not lie in the domain itself.

Use coordinates with $`o=(0,0)`$ and $`z=(L,0)`$. Each turn has a point $`(L/2,y_i)`$ by connectedness and projection onto the first coordinate. Choose one such point per turn. We have $`|y_i|\lt 2s`$. Group nonzero heights by sign and the integer part of $`K|y_i|/s`$, with one separate group for zero.

No group contains three turns. Indeed, take three in time order and let $`S`$ run between the chosen points of the first and third. It contains the middle turn, even if consecutive turns share endpoints. The chosen endpoints of $`S`$ are distinct by injectivity since the intervening turn has positive duration. This rules out the zero group. For any other group their chord length $`d`$ satisfies

```math
0\lt d\lt s/K,\qquad h=\max(|y_{\rm first}|,|y_{\rm third}|)>d .
```

The convex hull of $`S`$ contains the segment $`[o,z]`$ and the higher endpoint in absolute value. It therefore contains an isosceles triangle of base $`L`$ and height $`h`$. The minimum width of a triangle is its shortest altitude. Indeed, between successive directions where a supporting line contains an edge the width is a positive cosine arc, so its minimum occurs at an end direction. Here the shortest altitude is

```math
\min\left(h,\frac{Lh}{\sqrt{h^2+L^2/4}}\right)
\ge \min(h,L/2)>d .
```

Width is unchanged by taking convex hulls. Also the diameter of $`S`$ is at least $`L\ge s>Kd`$. This contradicts both alternatives on $`S`$. There are at most $`2\lceil 2K\rceil+1`$ groups and at most two turns per group, proving the bound.

The intervals $`[2^j r/2,2^{j+1}r/2)`$ for integers $`j\ge0`$ meet the range of the $`M_i`$ for at most $`1+\log_2(3D/r)`$ values of $`j`$. Hence

```math
k\le |w(p)|\lt 4+N\left(1+\log_2(3D/r)\right).
```

Rearranging proves the theorem.

## Area and the square peg problem

Set $`q=2^{-1/N}`$ and $`C=6\cdot 2^{4/N}`$. As observed in §8.2 of the source, the level set $`|w|\ge k`$ is contained in two disks of radius $`Cq^kD`$. For an arc of zero planar measure, the integral in Problem 1 consequently satisfies

```math
\int_{\mathbb R^2}|w(p)|\,dp
\le 2\pi C^2 D^2\sum_{k\ge1}q^{2k}
=\frac{2\pi C^2q^2}{1-q^2}D^2 .
```

This gives Lemma W. The estimate works directly on continuous arcs, including those meeting their chord infinitely often. Paloviita's Proposition 43 now puts every failure of local Liouville regularity on a zero-area Jordan curve in the set of points with arbitrarily small fat subarcs nearby. The existence of such subarcs leaves the general problem open.

For the order of growth, consider the logarithmic spiral $`e^{(1+i)t}`$ for $`-2\pi k\le t\le0`$ with integer $`k\ge1`$. Every subarc has length at most $`\sqrt{2}`$ times its chord by comparison with the radial increment. Its winding after closure about the origin is $`k`$, the nearer endpoint is at distance $`e^{-2\pi k}`$, and the diameter stays between $`1-e^{-2\pi k}`$ and $`2`$. Thus the logarithmic dependence on the endpoint distance cannot be replaced by a sublogarithmic bound.

## Source and status

Paloviita's §8.2 mentions an unrefereed attempt and states the implication from the endpoint estimate to Lemma W. The paper leaves the endpoint estimate as Conjecture 1. Its source is at https://github.com/ollipal/inscribed-square-problem/blob/ebc19fad3485b39476a5e7092803d4ad0c3c42b4/papers/profile/profile_open.tex . The proof above uses the source's turn decomposition and nesting. The two steps to check separately are moving the pole in the complement and bounding the number of turns of a given size by a triangle on a common segment. No priority over an unidentified earlier argument is asserted. This is a written research candidate without Lean verification.
