# Six measurable colours on the unit sphere

**Theorem.** Five unit-distance-independent Borel sets cannot cover almost all of $`S^2\subset\mathbb R^3`$. In particular the measurable chromatic number of the sphere of radius one for chord length one is at least six.

All measures on the sphere refer to surface area. A completed-measurable proper colouring gives disjoint independent Borel sets with conull union, by taking Borel subsets of full relative measure. Conversely we only have to treat disjoint sets since ties in a cover can be broken in order. We can further delete from each class the complement of its essential support, losing only a null set. The essential support consists of points having positive measure of the class in every neighbourhood.

[Greg Malen, Theorem 1.1](https://arxiv.org/abs/1412.2091) gives five at this radius. The main input here is [Nico Pelleriti's proof of nine colours in space](https://lemmata.iol.berlin/three-space-nine), in particular his work on spherical partitions in Sections 5–10. He proved that five such classes would admit a circle meeting all five. We remove the need to exclude such circles. The new steps are a two-centre argument for finiteness and a rotation count that rules out the pentagon. We give the precise dependencies below and in the [source notes](sources.md).

## 1. Angular palettes

Suppose there are five classes as above. Two unit vectors are at distance one exactly when their dot product is $`1/2`$. At a pole $`p`$ on the sphere parametrize the circle of unit neighbours by

```math
 y_p(t)=\tfrac12p+\tfrac{\sqrt3}{2}u_p(t),
 \qquad u_p(t)=e_1\cos t+e_2\sin t
```

in an orthonormal frame of the tangent plane. Longitudes are taken modulo $`2\pi`$. The unit step on this circle is $`\theta=\arccos(1/3)`$ because the dot product of two points is $`(1+3\cos(t-s))/4`$. The rotation by $`2\theta`$ is ergodic. Indeed a rational multiple of $`\pi`$ would make $`2\cos\theta=2/3`$ an algebraic integer.

The persistent graph $`G_p`$ on the five labels has an edge $`ij`$ for distinct labels when in every ball around $`p`$ the product area of pairs of colours $`i,j`$ at distance less than $`h`$ fails to be $`o(h^3)`$ as $`h\downarrow0`$. Edge membership is closed in $`p`$. In particular each endpoint class of an edge has $`p`$ in its essential support.

We use the angular trace results of Pelleriti. A trace is a joint weak $`L^2`$ limit of the indicator functions on circles tending to the displayed circle, in frames tending to the chosen frame. The sampled circles must be covered almost everywhere in longitude. The entries are nonnegative and sum to one almost everywhere. Include a trace vanishing in both labels of each persistent edge, and two fixed-axis traces from heights tending to $`1/2`$ from opposite sides. The first choice is [the avoiding-trace lemma](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/AngularTraces.lean), and the other two follow by Fubini and weak compactness. We may add finitely many other traces.

Write $`P_p(t)`$ for the union of the positive labels over these traces. We use the following properties, drawing on [AngularPalette](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/AngularPalette.lean) and [angular compatibility](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/AngularCompatibility.lean).

* Almost everywhere $`1\le |P_p(t)|\le2`$, and $`P_p(t)`$ is disjoint from $`P_p(t+\theta)`$.
* For almost every longitude $`t`$, almost every point on the unit-neighbour circle of $`y_p(t)`$ has colour outside $`P_p(t)`$. The measures in this statement are longitude and then arc length.
* The palette is not contained in the endpoint pair of any persistent edge, almost everywhere. This last fact follows directly from our choice of avoiding traces.

The first two assertions concern a fixed partition at a fixed pole. We will only combine them for finitely many poles at a time. In particular we never assume an exceptional set can be chosen uniformly over the sphere.

A persistent triangle would force at least one of the other two labels into the palette almost everywhere. Selecting one would give a measurable two-colouring of the step, impossible by ergodicity of the double step. For a persistent square labelled $`0,1,2,3`$ in order, the possible states are the two diagonals $`\{0,2\},\{1,3\}`$ and palettes containing 4. All three states have positive measure, since adjacent steps always have different states. Moreover class 4 has zero area on some neighbourhood of the pole by [Pelleriti's persistent-square lemma](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/PersistentCycles.lean). Thus a cyclic graph is exactly a square with an isolated vertex or a pentagon. Indeed a chord would give a triangle in either cycle. At a pentagon almost every palette is a diagonal pair, since all singletons and edges are excluded.

## 2. Two coordinates from one other pole

We record the relevant change of variables. Fix $`q`$ and a point $`z`$ at angular distance $`0<\alpha<2\pi/3`$ from it. Write $`z=q\cos\alpha+u_q(\phi)\sin\alpha`$. The two longitudes with $`y_q(t)\cdot z=1/2`$ are

```math
 s=\phi-\beta(\alpha),\quad t=\phi+\beta(\alpha),\qquad
 \cos\beta(\alpha)=\frac{\tan(\alpha/2)}{\sqrt3}.
```

Here $`0<\beta<\pi/2`$ and $`\beta'(\alpha)\ne0`$. Thus $`(s,t)`$ are smooth local coordinates. **For area-almost every such point, its colour belongs to neither $`P_q(s)`$ nor $`P_q(t)`$.** In a small coordinate rectangle, fixing either variable parametrizes an arc of the corresponding neighbour circle with nonzero speed. Apply the second angular assertion, Fubini and change of variables. Countably many rectangles suffice. This justification is needed since a trace is not a pointwise restriction of a class to a particular circle.

## 3. There are only finitely many cyclic poles

### Squares

Suppose distinct square poles $`q`$ converge to a square pole $`p`$, after passing to one fixed labelling. A limit of such poles is again such a pole by closedness. Choose the tangent frames continuously near $`p`$. Take a neighbourhood $`U`$ of $`p`$ on which label 4 has zero area. At $`p`$ the set $`E`$ of longitudes with palette $`\{0,2\}`$ has positive measure. Choose $`\eta>0`$ small enough that for **every** longitude $`s`$, a positive-measure subset of $`t\in E`$ satisfies $`|\sin(t-s)|\ge\eta`$. The discarded measure is bounded by $`4\arcsin\eta`$.

For these separated pairs the equations

```math
 y_p(t)\cdot z=y_q(s)\cdot z=1/2,\qquad z\in S^2,
```

have a solution near $`p`$ in $`U`$ when $`q`$ is sufficiently close. At $`q=p,z=p`$ the two tangent gradients have determinant of absolute value $`3|\sin(t-s)|/4`$. The implicit function theorem and compactness of the separated parameter set give uniform closeness and smooth local solution branches. Shrink the neighbourhood so the angular distances to both poles are less than $`2\pi/3`$.

For fixed $`q\ne p`$ discard the at most two values of $`s`$ with $`y_q(s)\cdot p=1/2`$, and similarly the at most two values of $`t`$ with $`y_p(t)\cdot q=1/2`$. Then $`z\ne p,q`$. Each longitude derivative of its own equation is nonzero by the two-root formula in Section 2. Implicit differentiation now shows that the solution map from $`(t,s)`$ to $`z`$ has full rank. Hence almost all pairs on these branches see a covered point, the exclusions of Section 2 for both poles, and no label 4.

But at $`q`$ a positive measure of $`s`$ have palette $`\{1,3\}`$. Pairing them with the separated part of $`E`$ gives a positive product measure of parameters excluding all four other labels. This contradiction rules out accumulation of square poles.

### Pentagons

We first give a slicing observation. Work in a coordinate rectangle with compact closure in a smooth chart, with a measurable partition almost everywhere. Fix a label $`i`$ and a set $`J`$ of other labels. Suppose the four-dimensional measure of pairs in the rectangle with colours $`i`$ and in $`J`$ at Euclidean separation below $`h`$ is $`o(h^3)`$. Let $`S`$ be a measurable set of first coordinates such that on almost every corresponding vertical interval only $`\{i\}\cup J`$ occur almost everywhere. Then almost every such interval has either no $`i`$ or no $`J`$ up to null sets.

To see this, take a density point $`s`$ of $`S`$ at which almost every point along the interval is a planar Lebesgue point of its class, using Fubini. If both parts occur in positive length, choose one Lebesgue point in each. As $`h`$ decreases, the fraction of $`i`$ on a square of side $`2h`$ centred along the intervening segment varies continuously from above to below one half. At a centre with fraction one half, the fraction outside $`\{i\}\cup J`$ is $`o(1)`$ uniformly on the segment by density of $`S`$ at $`s`$. The square therefore contributes at least a constant times $`h^4`$ to the pair measure at separation $`3h`$.

For clarity, this pointwise cost implies the assertion on lines. Take rational closed subintervals of the vertical range. If the failure set has positive measure, on one such subinterval a positive measure of first coordinates admit these squares for all sufficiently small dyadic $`h`$, with fraction of $`J`$ at least one quarter. The measure of first coordinates admitting a square is then bounded below along these scales, by Fatou's lemma. These projection sets are measurable by continuity of the two fractions on compact interior rectangles, exhausting the first-coordinate range by compact intervals as well. A maximal $`3h`$-separated selection gives at least a constant times $`1/h`$ disjoint squares, contradicting $`o(h^3)`$.

Now take distinct persistent pentagon poles $`p,q`$ of the same cyclic labelling with angular separation less than $`2\pi/3`$. Work in a small rectangle of Section 2 around $`p`$ using pole $`q`$. Shrink it inside a neighbourhood of $`p`$ witnessing negligible pair measures for all nonedges of this pentagon. The estimates hold in the rectangle by bounded distortion of distances and area.

For a fixed first coordinate, the forbidden diagonal has the form $`\{i-1,i+1\}`$ modulo five. Only $`i,i-2,i+2`$ remain. Apply the slicing observation on the set of first coordinates giving this diagonal, with $`J=\{i-2,i+2\}`$. Thus the positive-length profile on almost every vertical interval lies in a vertex or edge of the pentagon. The same holds horizontally.

For almost every pair of intervals, the two profiles meet, by Fubini applied to the colour at the intersection. Fix a horizontal profile meeting almost every vertical profile. It lies in an edge, so all such vertical profiles lie in that edge and its two neighbouring vertices. One label has zero area in the rectangle, contradicting persistence at $`p`$.

There are only finitely many possible cyclic labellings. Compactness gives the claimed finiteness in both cases.

## 4. Obtaining interfaces

We spell out how to use the topological part of Pelleriti's proof without a hypothesis on rainbow circles. We need a cyclic pole $`p`$ and, for every edge $`ij`$ of its cycle, a compact connected set $`K_{ij}`$ containing $`p`$ and at least one other point. The required exclusion is

```math
 \min_{x\in K_{ij}}\|x-z\|<1<\max_{x\in K_{ij}}\|x-z\|
 \quad\Longrightarrow\quad
 z\notin\mathop{\mathrm{supp}}(A_i)\cup\mathop{\mathrm{supp}}(A_j).
```

Here $`A_i`$ denotes class $`i`$ and the supports are essential. The ingredients below are earlier results. We keep both cycle lengths throughout this step.

* Use the **finite** set of cyclic poles from Section 3 in [Pelleriti's unfillable cap lemma](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/ChargedCaps.lean#L68), with threshold $`1/40`$ and local patches on which every missing edge has negligible pair mass. Such patches exist by definition, including at the cyclic poles. The lemma only assumes that the persistent graphs off this finite set are forests. The map involved is the normalized positive part of the five small-rotation fractions above threshold, modified on exceptional caps.
* Choose small common inner radii $`r_n`$ decreasing geometrically to zero with all core caps disjoint. Take scales tending to zero and exceptional caps of total radii less than $`r_n/4`$. At some core the boundary map is unfillable in the complete graph on the five vertices. Pass to a subsequence with the same pole $`p`$. Choose a fixed band of radii $`[a,2a]`$ inside its patch and clear of the other cores. Each exceptional cap can spoil at most its diameter in radii, so we can use an outer circle in this band clear of all exceptions. This is the selection in [ChargedAnnulus](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/ChargedAnnulus.lean#L16-L35). Its use of the no-rainbow premise is solely to obtain the finite set, which we supplied directly.
* The modified map takes values in the complete graph throughout these annuli and in $`G_p`$ on the outer circle, with vertices allowed. By [the crossing lemma](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/AnnularCrossings.lean#L54), the edges whose midpoint fibres have connected compact crossings contain a cycle. Each crossing hits the outer circle, so each of these edges belongs to $`G_p`$. It follows that its unique cycle has a crossing for every edge.
* Take a simultaneous Hausdorff limit of one such crossing per edge, passing to a subsequence. The limits are connected, contain $`p`$ and reach distance at least $`a`$. At each midpoint both endpoint coordinates are positive. [Continuum exclusion](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/ContinuumExclusion.lean#L31) therefore gives the displayed implication, since the exceptional radii are summable. In brief, almost every $`z`$ avoids the unit neighbours of the exceptional caps eventually. A strict crossing survives approximation and then hits the unit circle about $`z`$ where both label fractions exceed the threshold. Neither label can have limiting fraction one at $`z`$. Strict crossing is open in $`z`$, which upgrades the almost-everywhere statement to exclusion from the supports.

For each edge choose a limiting unit secant $`v_{ij}`$ of $`K_{ij}`$ at $`p`$, using that $`p`$ is not isolated. It lies in the tangent plane. Give the edge the sign of $`v_{ij}\cdot u_p(t)`$, away from its two zero directions. A positive sign means that some $`x\in K_{ij}`$ satisfies $`x\cdot y_p(t)>1/2`$. For every $`z`$ sufficiently near $`y_p(t)`$ with $`p\cdot z<1/2`$ we therefore have strict crossing, using $`x,p`$. Both endpoint labels are excluded there. A negative sign gives the opposite half-neighbourhood. The exclusion holds pointwise since our classes lie in their supports.

**If the cycle is a square, this is already impossible.** After relabelling, we have a persistent square, all representatives in essential support, the four edge-avoiding and two one-sided traces of Section 1, and exactly the [four one-sided strip exclusions](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/SquareStripGeometry.lean#L36-L53). These are the hypotheses of [Pelleriti's `square_traces_impossible`](https://github.com/ZIB-IOL/lemmata/blob/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/ThreeSpaceNine/SphereRainbow.lean#L56-L67). This input is the local square theorem, preceding his rainbow-circle conclusion. Its statement has no condition about rainbow circles.

## 5. The pentagon cannot turn fast enough

Let the edges be $`e_i=\{i,i+1\}`$ modulo five. For almost every $`t`$ the palette is a diagonal, and each one-sided trace has a nonempty set of positive labels inside that diagonal. By Section 4 the trace from below can only use vertices whose two incident signs are negative. The trace from above can only use vertices whose two signs are positive. Indeed, each strict sign gives an open strip of exclusion about the longitude for all sufficiently close heights on its side. A countable cover by such neighbourhoods and weak convergence give the assertion almost everywhere.

Hence we need consecutive positive edges and consecutive negative edges. One sign occurs twice and the other three times. The two minority edges must be $`e_{m-1},e_m`$ for a unique $`m`$. The majority edges then also form a run. One of the two colours must be $`m`$ and the other is $`m+2`$ or $`m-2`$. Equivalently, writing $`D_j=\{j-1,j+1\}`$,

```math
 P_p(t)=D_{m(t)+\varepsilon(t)},\qquad \varepsilon(t)\in\{-1,1\}.
```

There are ten possible sign strings. Denote by $`M(m,b)`$ the string with minority sign $`b`$ and minority vertex $`m`$. Order them cyclically by the successor rule

```math
 M(m,b)\longmapsto M(m+2,-b).
```

One step flips just the sign of $`e_{m-2}`$. In five steps each sign flips once. Consequently Hamming distance on these ten strings is exactly the shorter distance along this ten-cycle. This holds also at distance five, between opposite strings.

In a half-turn beginning at any regular longitude, each cosine changes sign exactly once. The string is constant and valid on every open interval between changes. Several cosines may change together. At a jump with $`r`$ simultaneous changes, join the two strings by a shortest path of $`r`$ edges in the ten-cycle. The concatenation has length five between opposite strings. It must proceed in one orientation throughout. The next half-turn is the sign reversal of the first and therefore has the same orientation, using the corresponding paths at ties. If needed, reverse the cyclic labelling of the pentagon so that a forward change adds two to $`m`$ modulo five.

Let $`c(t)`$ count sign flips, with multiplicity, between $`t`$ and $`t+\theta`$. Then

```math
 m(t+\theta)-m(t)\equiv 2c(t)\pmod 5,\qquad
 \frac1{2\pi}\int_0^{2\pi} c(t)\,dt=\frac{5\theta}{\pi}.
```

For the integral, each of ten flip events belongs to a window of length $`\theta`$ for exactly $`\theta`$ units of starting angle. Disjoint diagonals have indices differing by one modulo five, in either direction. Therefore almost everywhere

```math
 2c(t)+\varepsilon(t+\theta)-\varepsilon(t)\equiv \pm1\pmod 5.
```

This even integer is at least $`-2`$. The first even integer in the two permitted residue classes at or above $`-2`$ is four. Integrate. The two translated sign terms cancel, yielding $`5\theta/\pi\ge2`$. Yet

```math
 \cos\theta=\tfrac13>\frac{\sqrt5-1}{4}=\cos(2\pi/5),
```

so $`5\theta/\pi<2`$. This eliminates the last cycle and proves the theorem.

The [finite checker](verify.py) independently enumerates the sign strings and palette transitions. The proof above covers the measure, topology and rotation steps, including coincident sign changes.
