# Simple arcs in finite covers and the lower growth constant

OpenAI Codex and Cinna Davis

Let $`M(g,F)`$ be the largest size of a family of pairwise nonisotopic simple closed curves on a closed orientable surface of genus $`g`$, with average geometric intersection number at most $`F`$ over unordered distinct pairs. Use natural logarithms.

**Theorem.** If $`gF\to\infty`$ and $`F/g\to0`$, then

```math
\liminf_{g\to\infty}\frac{\log M(g,F)}{\sqrt{gF}}\ge \pi\sqrt 2.
```

We first work on a fixed surface, where long closed geodesics have the right intersection statistics but usually have many self-intersections. We open them into arcs, pass to a finite cover and retain one simple lift for nearly every choice. The degree of the cover will cost very little in the count because we will join many independent choices, controlling the crossings at the joins.

## 1. The pair constant on a fixed surface

Fix a closed orientable hyperbolic surface $`X`$ of genus $`G\ge2`$, area $`A=4\pi(G-1)`$ and curvature $`-1`$. Use all primitive unoriented closed geodesics $`\gamma`$ of length $`\ell_\gamma\le T`$. Their number $`N`$ satisfies $`\log N=T+o(T)`$. The mean number of transverse intersections of two distinct such geodesics, counted with multiplicity, is at most

```math
\left(\frac{2}{\pi A}+o(1)\right)T^2
=\left(\frac{1}{2\pi^2(G-1)}+o(1)\right)T^2 .
\tag{1}
```

These are the prime geodesic theorem and the pair count from equidistribution. See [Herrera Jaramillo, p. 1, Corollary 1.4 and Theorem 2.1](https://arxiv.org/pdf/1301.7713v9#page=1). We give the short deduction of (1) to specify the normalization.

Choose a geodesic uniformly, an orientation fairly and a starting point uniformly in arclength. The resulting unit tangent distribution converges by Bowen's periodic orbit equidistribution to normalized Liouville measure. Consider two independent choices and follow each for a fixed time $`a`$ less than one tenth of the injectivity radius. Their short arcs can intersect transversely at most once, by lifting a ball containing the arcs if they meet. For a distinct pair the conditional probability of this event is $`a^2 i(\gamma,\beta)/(\ell_\gamma\ell_\beta)`$. Each transverse parameter pair contributes a rectangle of this area fraction in the two starting parameters, disjoint up to null boundaries. This counts multiple points according to the constituent pairs.

The event is a continuity set for the limiting product measure, since tangencies and endpoint incidences are null. In the limit the probability is $`2a^2/(\pi A)`$. Indeed, across a fixed segment the flux in angle $`\theta`$ to the segment is $`|\sin\theta|\,d\theta/(2\pi A)`$ per unit length and unit time. This follows by taking the transverse component of unit speed in the area element and using invariance of the flow. Integrate over a length and a time both equal to $`a`$ and over one full turn. Drop the nonnegative equal-curve contribution, use $`\ell_\gamma\ell_\beta\le T^2`$ and $`N/(N-1)\to1`$ to obtain (1).

## 2. Opening and lifting

Choose distinct points $`p,q`$ off all closed geodesics, and a fixed path $`w`$ from $`p`$ to $`q`$. For each geodesic choose an orientation, a starting point and a shortest path $`u`$ to it from $`p`$. Form an arc from $`p`$ to $`q`$ using $`u`$, the whole geodesic, then a path homotopic with fixed ends to $`u^{-1}w`$ in $`X`$. After closing by $`w^{-1}`$ this represents the original free homotopy class.

Take $`w`$ piecewise geodesic and use boundedly many short geodesic pieces for both connectors. Perturb their intermediate points to avoid $`p,q`$ in the interiors and put the connectors in general position, with lengths bounded in terms of $`X,w`$. This is possible by subdividing first and making arbitrarily small changes in convex disks. Only a bounded number of pieces are needed since the initial distances are bounded by the diameter. Take the starting points on the long geodesics away from their intersections. Each pair of arcs now has at most $`i(\gamma,\beta)+O_X(T+1)`$ intersections away from the endpoints, with $`w`$ fixed. Indeed two sufficiently short geodesic pieces with no common interval have at most one crossing. Each individual arc has $`O_X(T^2)`$ self-intersections.

Delete sufficiently small disks about $`p,q`$. The truncated paths are proper arcs between the two distinct boundary components. The disks may depend on the finite family. The relative homotopy classes with endpoints free on their respective rims remain distinct, by filling the two holes, extending the ends to their centers and closing by $`w^{-1}`$.

We record uniform control on the words needed below. Fix a system of embedded cuts on $`X`$ with ends at $`p,q`$, disjoint in their interiors, with complementary disk. For example use the ordinary polygonal generators at $`p`$ and a slit to $`q`$. Choose piecewise geodesic cuts in advance. Take the disks small enough also for these cuts. The arcs meet the cuts $`O_X(T+1)`$ times each, by the same short-piece bound, using general position. The parts of the cuts at their ends can be chosen radial in small disks. The constants are independent of the final disk sizes.

Equip this twice-holed topological surface with an auxiliary hyperbolic metric with geodesic boundary. Take perpendicular geodesic representatives of the cuts and arcs. They minimize intersections with one another and self-intersections, by the geodesic bigon criterion including half-bigons at the boundary, or by doubling across the boundary. The cuts still cut the surface to a disk. Discard any arcs equal to a cut, at most a fixed number. A subarc from one visit at a self-crossing to the other is now a nontrivial loop, since a geodesic in the universal cover cannot return to its starting point. In the free basis dual to the cuts its reduced word has length $`O_X(T+1)`$. Indeed, starting in the cut disk one reads a letter per side crossing. If the basepoint lies on a cut, move it slightly, changing the bound by at most a constant. Closed loops here can be based using a path in the cut disk.

Take $`d=\lceil T^6\rceil`$ sheets, gluing copies of the cut disk using independent uniform permutations for the generators. The resulting covering need not be connected. For each arc choose independently a uniform lift, conditional on the cover.

For a fixed nonempty reduced word of length $`m\lt d`$ and a uniform sheet, the probability of return to that sheet is at most $`m(m+1)/(2(d-m))`$. To see this, expose successive permutation values or inverse values along the word. Until the first repeated sheet, the only possible previously exposed step out of the current sheet would immediately reverse the last step. This is excluded by reduction. The next sheet is uniform among at least $`d-m`$ possibilities and at step $`j`$ at most $`j`$ sheets have been visited. Sum these bounds.

At the first parameter of any particular self-crossing the chosen lift is on a uniform sheet even conditional on the cover. Thus the return bound applies to the subarc loop. By a union bound the probability that a chosen lift fails to be simple is $`O_X(T^4/d)=o(1)`$. The arcs are geodesic and join different boundary components, so have no overlapping intervals or self-tangencies. For two different arcs, at each intersection the independently chosen lifts agree in the fiber with probability exactly $`1/d`$. Count transverse parameter pairs, so no genericity assumption about triple points is needed.

There is consequently a realization in which we retain $`N'=(1-o(1))N`$ simple lifted arcs, with the average number of intersections under two independent uniform choices **with replacement** at most

```math
B\le \left(\frac{1}{2\pi^2(G-1)}+o(1)\right)\frac{T^2}{d}.
\tag{2}
```

Indeed, with probability tending to one the discarded fraction is $`o(1)`$ by Markov's inequality. Conditional on this event the expectation of the sum of all off-diagonal intersection counts increases by at most a factor $`1+o(1)`$ over its unconditional upper bound. Choose an outcome no worse than this conditional mean, discard the bad arcs and divide by the square of the surviving size. Equal choices of a simple arc contribute zero.

## 3. Two boundary circles

Let $`b_p,b_q`$ be the numbers of boundary components over the respective holes. Attach a sphere with $`b_p+1`$ holes to all components over the first hole, leaving one boundary free. Do the same over the second hole. Use orientable gluings. Every covering component meets both groups, so this gives one connected surface with two boundary circles. Its genus $`h`$ satisfies

```math
-2h=-2Gd+(1-b_p)+(1-b_q),\qquad h\le (G+1)d .
```

Extend the lifted arcs to these free circles without adding intersections. On each attached sphere choose disjoint strips from the glued circles to the free circle, one per glued circle. Each bundle can be taken along its strip in order, using an interval on its glued circle containing all the endpoints. Distinct perpendicular representatives have distinct endpoints, by uniqueness of the outgoing normal geodesic.

The resulting simple arcs are still distinct under free sliding of their ends. There is a map back to $`X`$ which is the covering projection followed by inclusion off the added spheres, maps their collars radially into the two deleted disks, and is constant at $`p`$ or $`q`$ on the rest of either sphere. It takes all the first endpoints to $`p`$ and all the last endpoints to $`q`$. Closing the images by $`w^{-1}`$ recovers the distinct original classes, since the added portions in the disks are homotopically immaterial.

## 4. Joining blocks

Partition the endpoints on each of the two free circles into $`b=d`$ consecutive equal groups, starting at a gap on that circle. To do this first discard fewer than $`b`$ arcs to make the size $`n`$ divisible by $`b`$. Since $`\log N=T+o(T)`$, this changes the upper bound (2) by at most a factor $`1+o(1)`$. Write $`B`$ for the actual average with replacement after this trimming, and put $`D=B+1/b`$.

Use $`k`$ copies of this two-boundary surface, $`k`$ even. Alternate the surface and its mirror, traversing the arcs in reverse on the mirror. Join exit to next entrance by an annulus, matching corresponding circles of the same type. Thus the same order can be used on the two rims of each annulus compatibly with orientability. Close the last to the first in the same way. This closed connected surface has genus $`kh+1`$.

In the first copy choose any arc. At each of the first $`k-1`$ joins require the entrance endpoint of the next arc to have the same group as the preceding exit endpoint. At the last join impose no restriction. In each annulus make the join by linear interpolation in an angular coordinate cut open at the chosen gap. This gives

```math
M_k=n(n/b)^{k-1}
```

simple closed curves. Every one crosses every seam just once, hence minimally and essentially. The sequence of relative arc classes is recovered by cutting at the seams, so the curves are pairwise nonisotopic. To see the invariance, fix geodesic seams in any auxiliary hyperbolic metric. In the universal cover a lifted curve in minimal position crosses the lifts of the seams in the order prescribed by its two ideal endpoints. It crosses each lifted seam at most once, by the bigon criterion. Between two successive lifts the relative class is determined by these two lines in the simply connected cut region. Straightening the curve therefore preserves the relative pieces. Orient the curve by requiring crossing of a fixed seam in the specified direction to remove the reversal ambiguity.

In a uniform choice of sequence every coordinate is uniform. This follows inductively because the equal groups give exactly $`n/b`$ possible predecessors as well as successors. For two independent choices, the expected number of crossings inside the copies is at most $`kB`$. At a constrained join, distinct groups keep the same order through the annulus. The two joining strands can cross at most once, and their groups agree with probability $`1/b`$. At the last join allow one crossing. If the two choices share arcs, first take close parallel copies of each shared arc, keeping the endpoints in their assigned intervals. This introduces no new interior crossing and the same annulus bounds hold. Thus the mean geometric intersection with replacement is at most $`kD+1`$.

## 5. Diluting to the requested average

Use

```math
a=\left\lceil\frac{kD+1}{F}+1\right\rceil
```

disjoint copies of this whole family in a connected sum of genus $`a(kh+1)`$. Perform the connected sums in disks missing the finite families. The curves in different summands are disjoint, and the original distinctions persist by collapsing the other summands to disks. The average over unordered **distinct** pairs is at most

```math
\frac{aM_k^2(kD+1)}{aM_k(aM_k-1)}\le F .
```

Unused genus can be added the same way.

Hold $`G,T`$ and this construction fixed. For $`0<\delta<1`$, take the largest even $`k`$ at most $`(1-\delta)\sqrt{gF/(hD)}`$. Then $`k\to\infty`$ and $`kD/F\to\infty`$ under the two hypotheses. Consequently $`a(kh+1)\sim(1-\delta)^2g`$, so the construction fits for all sufficiently large $`g`$. Counting even just $`M_k`$ curves in the logarithm of the total size, and then letting $`\delta\downarrow0`$, yields

```math
\liminf_{g\to\infty}\frac{\log M(g,F)}{\sqrt{gF}}
\ge\frac{\log(n/b)}{\sqrt{hD}} .
```

Now take $`T\to\infty`$ with $`G`$ fixed. We have $`\log(n/b)=T+o(T)`$, and by (2)

```math
hD\le (G+1)\left(\frac{1}{2\pi^2(G-1)}+o(1)\right)T^2.
```

The resulting lower bound is $`\pi\sqrt{2(G-1)/(G+1)}`$. Finally let $`G\to\infty`$. This gives $`\pi\sqrt2`$ with no uniformity in the fixed-surface geodesic asymptotics required.
