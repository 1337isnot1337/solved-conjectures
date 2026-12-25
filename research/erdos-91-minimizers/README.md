# Independent point replacements at a strict increase in the minimum distance count

Let $`\Delta(X)`$ be the set of positive distances determined by a finite planar point set $`X`$, and let $`f(n)`$ be the least possible size of $`\Delta(X)`$ for $`|X|=n`$. Erdős asked at https://www.erdosproblems.com/91 whether all sufficiently large $`n`$ have at least two non-similar minimizers. The remaining difficulty is where $`f(n+1)>f(n)`$. We give an obstruction to uniqueness at such an increase.

The count at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-91-minimizers/PLATEAUS.md gives at least a constant times $`\sqrt n`$ similarity classes whenever $`f(n)=f(n+1)`$ for large $`n`$. A separate argument at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-91-minimizers/CHOICES.md gives at least $`\lceil t/2\rceil`$ different squared-distance sums from $`t`$ independent replacements.

The scaling criterion at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-91-minimizers/SCALES.md applies even to disjoint minimizers. If a larger configuration realizes fewer than $`f(n)+c n^{1/3}`$ distances, for an absolute $`c>0`$, two minimizing $`n`$-subsets with different distance sets cannot be similar.

The stronger bound at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-91-minimizers/WHEELS.md replaces $`c n^{1/3}`$ in this criterion by $`c_\epsilon n^{1/2-\epsilon}`$ for each fixed $`\epsilon>0`$. It uses a polynomial relation between the edge lengths of a wheel.

## Result

Suppose $`f(n)=k<f(n+1)`$. Take $`n`$ sufficiently large, or just assume $`n>8(k+1)`$. Suppose a set $`Y`$ of $`n+r`$ points, $`r\ge1`$, determines exactly $`k+1`$ distances. Fix one of those distances $`d`$. Put an edge between points at distance $`d`$ to form a graph $`H`$ on $`Y`$ with $`e`$ edges.

Assume $`Y`$ contains a set $`X`$ of $`n`$ points with no edge of $`H`$. Equivalently, $`r`$ vertices suffice to cover the edges. Then **if all minimizers of size $`n`$ are similar**, we have

```math
e\ge 2r-2.
```

If equality holds, two isolated edges of $`H`$ are the diagonals of a square. For every choice of $`X`$ as above, its complement is independent in $`H`$ and consists of two vertices of degree one and $`r-2`$ vertices of degree two. The degree-one vertices are each on one of the two isolated edges. All other components are trees apart from at most one cycle component.

Consequently $`e\le 2r-3`$ suffices to prove non-uniqueness under the covering hypothesis. For $`e=2r-2`$ it suffices as well if $`Y`$ contains no square. In particular, when $`r=2`$ and $`e=2`$ the only exception left by this argument is a pair of diagonals of a square.

The extra covering hypothesis matters when $`e>r`$. A matching of $`r+1`$ edges, for instance, has no cover of size $`r`$. When $`e\le r`$ the hypothesis follows just by taking one endpoint per edge. The case $`r\ge3`$ and $`e\le r`$ is the earlier obstruction in the Open Math Agents submission at https://github.com/lefttosolve2/open-math-agents/pull/272603. Its precise statement and the proposed existence step are at https://github.com/lefttosolve2/open-math-agents/blob/cb59bed5c1ed5e7c9da7c1eaff0ebd68fbcad683/reductions/Erdos91.erdos_91.R3.H2.R1.lean. We have no proof that suitable sets $`Y`$ exist at every large strict increase. The original question remains open.

## Count independent replacements

Every independent $`n`$-set in $`H`$ determines exactly $`\Delta(Y)\setminus\{d\}`$ by minimality of $`k`$. Thus two such sets that are similar must be congruent, since rescaling their common finite positive distance set into itself requires scale one. There is no independent $`(n+1)`$-set by the strict increase.

Fix $`X`$ and let $`Q=Y\setminus X`$. Every point of $`Q`$ has a neighbor in $`X`$. Write $`L`$ for the set of points of $`Q`$ having just one such neighbor, and let $`q`$ count edges within $`Q`$. Then

```math
e\ge q+|L|+2(r-|L|),\qquad |L|-q\ge 2r-e.
```

Deleting at most one point per edge leaves an independent subset of $`L`$ of size at least $`|L|-q`$. Two independent points of $`L`$ cannot have the same neighbor in $`X`$, since replacing that neighbor by both points would yield an independent $`(n+1)`$-set. Each point of the independent subset can therefore replace its unique neighbor, and all these replacements can be made in any combination. In particular, for $`2r-e>0`$ we get at least $`2^{2r-e}`$ different minimizing sets.

If every such set is congruent, there are at most two independent replacements. Indeed let $`x_+,x_-`$ denote the two alternatives for one point and $`y_+,y_-`$ the alternatives for another. For the four choices compare the sum of squared distances over unordered pairs. Add the values for $`(+,+)`$ and $`(-,-)`$ and subtract those for $`(+,-)`$ and $`(-,+)`$. All terms cancel except the mixed term

```math
-2(x_+-x_-)\cdot(y_+-y_-)=0.
```

Thus the nonzero replacement vectors are pairwise perpendicular in the plane. This proves $`e\ge 2r-2`$ without using the size assumption on $`n`$.

## A common center

For an isometry $`g`$ put $`b(g)=|X\setminus gX|`$. This is half the size of the symmetric difference, so $`b(g^{-1})=b(g)`$ and $`b(gh)\le b(g)+b(h)`$. There is no nonidentity translation with $`b(g)\le 8`$. Indeed $`X`$ would split into at most eight maximal strings of consecutive translates, each containing at most $`k+1`$ points since its first point sees all the other points at distinct distances.

Suppose two distinct single replacements of the fixed set $`X`$ are possible and give sets congruent to it. Then all isometries with $`b(g)\le2`$ have a common fixed point $`O`$. Here are the details. An orientation-reversing member is a reflection since its square is a translation of defect at most four. A nonidentity orientation-preserving member is a rotation. If one such rotation $`R`$ exists, every other rotation in the family commutes with it, as the commutator is a translation of defect at most eight. Thus the rotations fix the center of $`R`$. For any reflection $`F`$ in the family, $`FRFR`$ is likewise a translation of defect at most eight, so $`FRF=R^{-1}`$. This forces $`F`$ to fix the same center. If the family has no nonidentity rotation but has two distinct reflections of defect at most one, their product supplies such a rotation. In the application below, either a rotation already exists or two such distinct reflections exist, because the two single replacements give distinct images of $`X`$.

## Two independent replacements must form a square

Consider two independent replacements with the other $`n-2`$ points $`S`$ fixed. All four sets $`S\cup\{x_i,y_j\}`$ for $`i,j\in\{-1,1\}`$ are congruent to the original $`X`$. The maps from $`X`$ all have defect at most two. Use the common center $`O`$ as origin. Invariance of the multiset of radii on changing one sign gives $`|x_+|=|x_-|`$ and $`|y_+|=|y_-|`$. The replacement vectors are perpendicular, both of length $`d`$. In suitable orthogonal coordinates, with $`h=d/2`$,

```math
x_i=(ih,a),\qquad y_j=(b,jh).
```

Repeat the mixed difference argument with the sum of **fourth** powers of distances. The only surviving contribution is from

```math
|x_i-y_j|^4=(2h^2+a^2+b^2-2ihb-2jha)^2.
```

Its mixed difference is $`32h^2ab`$, hence $`ab=0`$.

Suppose after interchanging axes and pairs that $`a\ne0`$ and $`b=0`$. The two pairs then lie on different circles about $`O`$. In each of the four configurations take the vector sum on each of these two circles. The first sum depends only on $`i`$ and the second only on $`j`$. Their lengths are invariant, so the sums have the form $`A_i=(ih,c)`$ and $`B_j=(u,jh)`$. Their dot product is invariant too. Varying each sign gives $`c=u=0`$.

An orthogonal map taking the configuration for $`(i,+)`$ to that for $`(i,-)`$ must therefore be reflection in the horizontal axis. Such a map exists by composing the congruences from $`X`$. It is the same reflection for both $`i`$. Taking the set difference between the two input configurations and between their images shows that this reflection fixes $`x_+`$, contradicting $`a\ne0`$. Thus $`a=b=0`$, so the two edges are perpendicular diameters of one circle.

In fact the congruences preserve $`S`$. The length of $`\sum_{z\in S}z+(ih,jh)`$ is constant over all signs, so $`\sum_{z\in S}z=0`$. The selected two points are determined as an unordered pair by their common radius $`h`$ and their nonzero sum. To see this, their midpoint is fixed and the chord is perpendicular to the radius through the midpoint. Thus each congruence carries the selected pair to the selected pair.

## Equality in the edge bound

Suppose $`e=2r-2`$ and all minimizers are similar. The graph on $`L`$ joining pairs that can be used together is the complement of $`H[L]`$. It has $`|L|\ge2`$ vertices and at most $`q\le |L|-2`$ missing edges. It is connected, since separating a nonempty proper part would require at least $`|L|-1`$ missing edges.

All the single replacements here refer to the same $`X`$, hence the center $`O`$ is common to all of them. Given any one replacement edge, the only possible partner is the other diameter perpendicular to it on its circle about $`O`$. Distinct vertices of $`L`$ define distinct unordered edges. The connected graph therefore has maximum degree one, forcing $`|L|=2`$. Now $`q=0`$ and the counting inequality is exact. Every remaining point of $`Q`$ has precisely two neighbors in $`X`$.

The same reasoning applies after either single replacement. The new complement must again have no edges. Therefore neither of the two replaced vertices of $`X`$ has any other neighbor in $`Q`$. This proves that the square diagonals are isolated edges.

## The other components at equality

Remove the two isolated edges. Regard each remaining vertex of $`Q`$ as an edge between its two neighbors on the remaining $`X`$ side. This gives a multigraph without loops. Any collection of $`j`$ such edges spans at least $`j`$ vertices, or replacing their endpoints by their $`j`$ corresponding points of $`Q`$ would enlarge $`X`$. Thus each component has at most one cycle, counting a parallel pair as a cycle.

One can exchange all vertices on a cycle for the points corresponding to its edges. This preserves independence and size. An attached tree would now leave an edge in the new complement, contrary to the equality analysis for that choice of $`X`$. So each cycle forms a whole component, and the choices on different cycles can be made independently.

In fact there is at most one cycle. For every choice of cycles to exchange, keep the same two selected square vertices. The resulting set has the same intrinsic center $`O`$. Indeed the isometries of defect at most two for this set include a nonidentity rotation by the two available single replacements, and the square argument identifies its unique center with the midpoint of the same diagonals. A congruence between two such sets conjugates their families of isometries of defect at most two, so it fixes $`O`$. It must also fix the nonzero sum of the two selected square vertices, because the sum of all other points relative to $`O`$ is zero in each case. Only two orthogonal maps fix a prescribed nonzero vector in the plane. From one fixed set, therefore, there are at most two images with the selected signs, ruling out two or more independently exchangeable cycles.

## A consequence for sets in the triangular lattice

The square exception is impossible even if just the initial $`X`$ is similar to a subset of the triangular lattice. Normalize two distinct common points of $`S`$ to $`0,1`$ in the complex plane. All coordinates of $`X`$ now belong to $`\mathbb Q(\sqrt{-3})`$ since normalizing divides differences of lattice points, possibly with conjugation. The same holds for each congruent configuration using those same two points. Thus the four square vertices would lie in that field, whereas the ratio of two adjacent oriented sides would be $`\pm i`$, which is impossible.

This last deduction only uses the stated lattice hypothesis. For context, the arithmetic rigidity result proposed at https://hexagonmath.org/pdf/2612.04304v3 is conditional on recent work discussed there. None of the preceding arguments requires that result. The eventual inequality $`n>8(f(n)+1)`$ already follows from the classical square-grid construction and the Landau–Ramanujan theorem, which give $`f(n)=O(n/\sqrt{\log n})`$. For comparison with earlier deletion arguments see https://www.erdosproblems.com/forum/thread/91 and https://github.com/lefttosolve2/open-math-agents/pull/181743.
