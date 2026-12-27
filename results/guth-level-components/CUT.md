# A cut system of total length at most a constant times genus to the three halves

OpenAI Codex and Cinna Davis

Let $`X`$ be a complete connected orientable hyperbolic surface of genus $`g`$ with $`s`$ cusps, of finite area and without boundary. Put $`N=2g-2+s>0`$. A cut system consists of $`g`$ disjoint simple closed curves whose complement is connected and planar.

**Theorem.** Such a surface has a geodesic cut system of total length at most $`C N\sqrt g`$ and a geodesic pants decomposition of total cuff length at most $`C N\sqrt{g+1}\log(2+N)`$. Here and below $`C`$ denotes an absolute constant, which may increase.

For closed surfaces the orders are $`g^{3/2}`$ and $`g^{3/2}\log g`$. These improve the bounds in Hugo Parlier, [*The full length of short pants*, Theorems 1.2 and 1.1](https://arxiv.org/pdf/2611.12473v1#page=2), by a factor of $`\sqrt{\log g}`$ in each case. The topological construction uses Parlier’s system of arcs and his two types of cuts from [§3](https://arxiv.org/pdf/2611.12473v1#page=7). The change is a metric selection rule on the circle. A single alternating pair with short gaps can replace a large family of pairwise alternating arcs.

These estimates concern sums. They give neither a bound of order $`\sqrt g`$ on every cuff of a closed surface nor a solution of [Guth’s Question 8.7.3](https://arxiv.org/pdf/1308.5417v3#page=24).

## 1. Choosing chords by the lengths of the gaps

Suppose a circle of circumference $`p`$ carries $`m`$ pairs of distinct points, with all $`2m`$ points different. Call two pairs alternating if their ends alternate around the circle.

**Selection lemma.** For any positive integer $`k`$, at least one of the following holds.

1. Two alternating pairs have their four ends joined in consecutive pairs by disjoint intervals of total length at most $`2p/k`$, each interval joining an end of one pair to an end of the other.
2. At least $`m/k`$ pairs are mutually nonalternating.

Divide the circle into $`k`$ equal intervals with division points missing all the endpoints. Number them cyclically modulo $`k`$. Sort pairs according to the sum modulo $`k`$ of their two interval numbers. One class contains at least $`m/k`$ pairs.

Within this class an interval $`i`$ has a unique partner $`j`$, possibly itself. Two different unordered pairs of intervals cannot alternate. Indeed, put the interval centers on a regular polygon. Chords between distinct centers with the same index sum modulo $`k`$ are parallel, by reflection about the same diameter. An interval paired to itself has no contacts to any other interval in this class. This argument is immediate also for $`k\le 2`$.

Consequently, if the class contains an alternating pair of chords, the two ends on each side lie in the same interval. Join the consecutive ends within those two intervals. If all four ends are in one interval, join the first two and the last two there. This gives the first alternative. Otherwise the whole class gives the second.

## 2. Surfaces carrying a short cellular graph

Let $`S`$ be a compact connected orientable Riemannian surface of genus $`q`$, possibly with boundary. Let $`G`$ be a finite connected piecewise smooth embedded graph containing its boundary, with disk faces and total length $`M`$.

**Graph estimate.** Given $`\eta>0`$, we can cut $`S`$ to a connected planar surface along $`q`$ disjoint simple closed curves of total length at most $`C M\sqrt q+\eta`$.

We may assume $`q>0`$. Collapse each boundary circle to a marked vertex, giving a closed surface. In the cellular graph there choose a spanning tree, then a dual spanning tree using edges off the first tree. The dual edges available are connected since an embedded tree does not separate the surface. Deleting the edges dual to the second tree merges the faces into a disk. By Euler’s formula there remain precisely $`2q`$ edges outside the first tree.

Expand the marked vertices back to boundary circles. A thin neighborhood of the tree and these circles is planar with one further boundary $`\beta`$. Its complement $`R`$ has genus $`q`$ and one boundary. The $`2q`$ remaining edges give disjoint proper arcs of $`R`$, with distinct ends on $`\beta`$, cutting it to a disk. The initial length of $`\beta`$ can be taken at most $`2M`$ up to arbitrarily small error. The sum of the arc lengths is at most $`M`$ up to the same convention. These comparisons follow by taking parallel copies along each edge and arbitrarily small detours at the finitely many vertices.

Maintain a connected planar part on the processed side of $`\beta`$, after cutting along the curves already recorded. On the other side there is a connected surface $`R`$ of genus $`h`$ with one boundary $`\beta`$ and $`2h`$ unused arcs cutting it to a disk. Cutting any subset leaves a connected surface, since the remaining cuts cannot rejoin distinct components. In a step, taking a collar of $`\beta`$ and thin bands along some arcs moves them to the processed side. This has the same effect on the remaining surface as cutting the specified arcs. Unused arcs are shortened slightly at their ends.

At genus $`h>0`$, apply the selection lemma with $`m=2h`$ and $`k=\lceil\sqrt{2h}\rceil`$ to the ends on the current $`\beta`$, of length $`p`$.

### An alternating pair

Use both arcs. The first band splits the boundary and the second rejoins the two new circles, since the ends alternate. The collar with its two bands has genus one and two boundary circles, the old and new frontier. In this piece follow both arcs, joining their ends by the two short intervals from the lemma. This gives a simple closed curve after a small displacement into the interior. It is nonseparating in the piece. A transverse arc across the first band crosses it once and has both ends on the same new frontier circle. Cutting along the curve therefore makes the piece connected and planar.

Record this one curve. If $`a`$ is the sum of the two arc lengths, the cost, up to an arbitrarily small error, is at most

```math
a+2p/k.
```

The remaining genus decreases by one. Gluing the cut piece to the previous planar part along just the old frontier preserves connectedness and planarity.

### Mutually nonalternating arcs

Take a family of $`t\ge 2h/k`$ mutually nonalternating arcs. The collar with their bands is planar and has $`t+1`$ outgoing circles. Indeed the attachments can be modeled by disjoint chords on a disk. Equivalently each successive band splits a circle. The remaining surface is connected, of genus $`h-t`$ by Euler characteristic. If $`a`$ is the sum of the lengths of the chosen arcs, the sum of the outgoing lengths is at most

```math
p+2a
```

up to an arbitrarily small error. Each old interval is used once and each arc twice.

The unused arcs connect these $`t+1`$ circles in a connected incidence graph. One way to see this is to recover the remaining surface from a collar of its boundary and the unused bands by capping the single disk face. Capping cannot connect components. Take $`t`$ unused arcs corresponding to a spanning tree of that incidence graph. Their bands join the $`t+1`$ collars into another planar piece with one outgoing boundary. The remaining surface still has genus $`h-t`$, now with just one boundary.

Record any $`t`$ of the $`t+1`$ interface circles between the two new planar pieces as cuts. The one uncut circle joins those pieces to each other. Thus after the cuts the enlarged processed part is again connected and planar. The cost is at most the displayed sum. Each recorded curve is a genuine cut, since the complement of the entire collection stays connected.

### Summation

At each step the length of the new frontier is at most its previous length plus twice the sum of the lengths of **all** arcs consumed in this step, including the connecting tree if used. Each original arc is consumed once, so throughout we have $`p\le 4M`$ up to arbitrarily small errors. If a step reduces the genus by $`d`$, the cost in either case is bounded by

```math
2a+C M\,d/\sqrt h
```

with the same error convention. In the first case $`d=1`$ and $`k\ge\sqrt{2h}`$. In the second $`d=t\ge 2h/k\ge c\sqrt h`$. The arc charges sum to at most $`2M`$. The successive genus drops satisfy

```math
\sum_{\mathrm{steps}}\frac{d}{\sqrt h}
\le \int_0^q x^{-1/2}\,dx=2\sqrt q.
```

At genus zero the remainder is a disk, and we have exactly $`q`$ cuts. There are at most $`q`$ steps. All parallel-copy errors can be taken arbitrarily small for this fixed finite graph. For instance choose a total error budget $`\delta`$ over the initial construction and the steps, use $`4M+\delta`$ in the frontier bound and finally take $`\delta`$ small enough in terms of $`q,\eta`$. This proves the graph estimate.

## 3. Completing the planar part

Suppose $`S`$ in the graph estimate has $`b`$ boundary circles and $`2q-2+b>0`$. It has a pants decomposition of total interior cuff length at most

```math
C M\sqrt{q+1}\log(2+2q+b)
```

up to arbitrarily small error. Here the graph estimate and this assertion refer to representatives, before taking geodesics.

Indeed choose the curves from §2, of total length $`U`$, in general position with the original cellular graph, with arbitrarily small change of length. The resulting planar surface has $`a=2q+b\ge 3`$ holes. It has a connected graph containing the boundary of length at most $`M+2U`$. Take the old graph split at crossings and the two copies of each cut. Each cut meets the graph since the faces are disks and every cut is essential. Inside each face the added arcs divide disks into disks. Thus after cutting, the new graph is cellular and is connected since the surface is connected.

For completeness the planar length estimate used here is the tree construction of [Parlier, Lemma 3.9](https://arxiv.org/pdf/2611.12473v1#page=17). After collapsing the boundary circles take a spanning tree. Expand the circles and take the outer contour of a thin neighborhood of the resulting union. Its length is at most $`2(M+2U)`$ plus arbitrarily small error. Each hole can be joined to a separate point of this contour by a short disjoint spoke across its own boundary collar, chosen away from tree attachments.

Use the linear order of these points obtained by cutting the contour at an unmarked point. Recursively bisect consecutive blocks as evenly as possible, down to singletons. A block is enclosed along its portion of the contour and the spokes to its holes. More precisely, take the outside boundary of a small regular neighborhood of the contour interval, its spokes and the indicated boundary circles. Choose the intervals for siblings disjoint and contained in the interval for their parent. Nested neighborhoods can be chosen from the children outward with arbitrarily small thicknesses. The enclosing curve costs at most twice the interval length plus the sum of the included boundary lengths and arbitrarily small error. At each depth these costs sum to at most $`C(M+2U)`$. There are at most $`\lceil\log_2 a\rceil+1`$ depths.

This gives the binary subdivision of a sphere with holes into pants after omitting peripheral curves and the redundant curve at the root split. Equivalently suppress the root of degree two in the binary tree to get a trivalent tree on the $`a`$ holes. The internal edges give the required $`a-3`$ cuts. Together with §2 the estimate follows.

## 4. Getting a graph of linear length in the hyperbolic surface

We include the details so that very short geodesics and long collars have no effect on the constants. This is the role of the thick-part graph in [Parlier, §2](https://arxiv.org/pdf/2611.12473v1#page=5).

Fix a small universal $`\epsilon>0`$, with $`4\epsilon`$ below a two-dimensional Margulis constant for displacement and $`\epsilon<1/10`$. Use the [thick-thin decomposition](https://legacy-www.math.harvard.edu/~ctm/papers/home/text/papers/real/real.pdf#page=30). For each simple closed geodesic of length $`\ell<\epsilon`$ remove the open collar of radius $`r`$ given by

```math
\cosh r=\frac{\sinh\epsilon}{\sinh(\ell/2)}.
```

At each cusp remove an open horoball quotient with horocycle length $`2\sinh\epsilon`$. These are disjoint embedded thin neighborhoods. In a hyperbolic cylinder the displacement $`D`$ by its generator at distance $`u`$ from the axis satisfies $`\sinh(D/2)=\cosh u\,\sinh(\ell/2)`$. In a cusp $`2\sinh(D/2)`$ is the length around the horocycle. These formulas follow from the hyperbolic distance formula in the upper half-plane, using a dilation and a translation, respectively. Thus the boundaries have generator displacement $`2\epsilon`$. Distinct lifts of the indicated neighborhoods cannot overlap except under the same cyclic stabilizer, by the Margulis lemma. The collar radius is greater than one and the boundary lengths $`\ell\cosh r`$ are bounded by $`2\sinh\epsilon`$.

All points in the compact remainder $`K`$ have injectivity radius at least $`\epsilon/2`$. Any element moving a lift by less than $`\epsilon`$ would belong to a cusp subgroup or have primitive translation length less than $`\epsilon`$ and put the point in one of the removed regions. Put $`\delta=\epsilon/100`$. Enlarge each component of $`K`$ by returning a strip of depth $`10\delta`$ along each boundary, and denote the enlarged components by $`S_i`$. The remaining gaps are annuli at short geodesics and cusp neighborhoods. All boundary lengths are still bounded by a universal constant. The total number of boundaries is $`O(N)`$, since the short core curves are disjoint essential nonparallel curves and there are $`s`$ cusps.

Take a maximal $`\delta`$-separated set on $`K`$ in the ambient metric. The disjoint embedded balls of radius $`\delta/2`$ and the area $`2\pi N`$ give $`O(N)`$ points. Join pairs at distance at most $`3\delta`$ by shortest segments. There are boundedly many neighbors per point by the same packing inside a ball of radius $`4\delta`$. These segments lie in the enlarged parts, since leaving one from $`K`$ requires travel of at least $`10\delta`$.

The segments and points in each enlarged part form a connected graph carrying its fundamental group. In fact any path in the corresponding component of $`K`$ can be partitioned into pieces of length less than $`\delta`$ and its subdivision points moved to net points at distance at most $`\delta`$. Net endpoints can be kept fixed. The short joining segments give a path in the graph. For a loop based at a net point, the replacement is a homotopy within the enlarged part, by filling each small comparison loop in the embedded ball of radius $`5\delta`$ centered at the starting point of the original piece. The enlarged part retracts to the original component. Add each new boundary circle and connect it to the graph by a normal segment through the returned strip and a short segment from the old boundary to the net. The total length over all components is $`O(N)`$. Subdivide at intersections, merging overlaps, to obtain finite embedded graphs.

Here is why the graphs are cellular. A connected embedded graph carrying first homology and containing the boundary of an orientable surface has disk faces. Take a thin regular neighborhood. A complementary component of positive genus would contain two curves meeting once, whereas any class carried by the graph pairs trivially with either of them. If a complementary component has two or more frontier circles, join two of them in the component and return through the connected regular neighborhood. The resulting loop meets one frontier circle once, again impossible for a class carried by the graph. Thus all complementary components are disks.

## 5. Returning to the whole surface

Write $`q_i,b_i,M_i`$ for the genera, numbers of boundary circles and graph lengths in §4. The pieces have negative Euler characteristic, $`\sum_i q_i\le g`$, $`\sum_i (2q_i-2+b_i)=N`$ and $`\sum_i M_i\le C N`$. Apply §§2–3 on these pieces. Adding the short core curves gives a pants decomposition of the full surface. The annuli and truncated cusps only extend collars at the cuffs and ends. The sum of lengths before straightening is at most

```math
C N+C\sum_i M_i\sqrt{q_i+1}\log(2+2q_i+b_i)
\le C' N\sqrt{g+1}\log(2+N).
```

For the cut system, take the cuts from §2 in all pieces and only the short core curves **outside** a spanning tree in the graph of pieces joined across the collars. The remaining pieces, cut open to planar surfaces, are glued along a tree and hence form one connected planar surface. This selects exactly $`g`$ curves. For $`g\ge 1`$ their total length is at most

```math
C N+C\sum_i M_i\sqrt{q_i}\le C' N\sqrt g.
```

For $`g=0`$ take the empty cut system. The topological curves in both constructions are essential and nonperipheral. Tightening to simple closed geodesics preserves disjointness and the decomposition type and cannot increase length. This gives the theorem.
