# Six measurable colours at obtuse steps

Consider ordinary round two-spheres in three-space, with a forbidden **chord of length one**. Measurability refers to completed surface area.

**Theorem.** For every $`1/\sqrt3\lt r\lt1/\sqrt2`$,

```math
 \chi_{\mathrm m}(S^2(r))=6 .
```

In fact five independent Borel sets leave positive area uncovered, and there is a Borel colouring with six colours. Together with the [result for acute steps](rotations.md) this gives

```math
\begin{aligned}
 \chi_{\mathrm m}(S^2(r))&\ge6
    &&(r>1/\sqrt3,\quad r\ne1/\sqrt2),
 \\ \chi_{\mathrm m}(S^2(r))&=6
    &&(1/\sqrt3\lt r\le\sqrt3/2,\quad r\ne1/\sqrt2).
\end{aligned}
```

Both omissions matter. At $`1/\sqrt2`$ orthogonality permits four colours. At $`1/\sqrt3`$ the [answer to Malen’s question](https://github.com/1337isnot1337/solved-conjectures/blob/a85ed7afbdaf976f3300a12fa4ff9cdced38221f/research/malen-five-sphere/proof.md) gives five. Both are classical upper bounds. This paper gives no lower bound of six for arbitrary nonmeasurable colourings of those intervening spheres.

Here the angle subtended by a forbidden chord on a neighbour circle exceeds a right angle. Thus four arcs of this length can cover that circle, defeating the [earlier count](radii.md#3-the-square-cannot-separate-the-sides). We will show that on almost all of each arc a particular **state** of the angular palette is forced. There are at most four arcs in the square case. A repeated state makes two of the arcs as long as the step itself. Then pairs of nearly opposite longitudes rule out all the colours present near the pole. In the pentagon case a change of side for a label costs two interfaces at the same point. This is too expensive.

## 1. Reduction to four or five interfaces

Rescale to the unit sphere. Put

```math
 d=1/r,\qquad b=1-\frac{d^2}2\in(-1/2,0),\qquad
 \rho=\sqrt{1-b^2},\qquad \theta=\arccos\frac b{1+b}\in(\pi/2,\pi).
```

At a pole $`p`$ write $`y_p(t)=bp+\rho u(t)`$, where $`u(t)`$ is the tangent unit vector of longitude $`t`$ in a fixed orthonormal frame. This parametrizes the neighbour circle $`C_p`$ of chord length $`d`$ from $`p`$. On that circle the step for chord length $`d`$ is $`\theta`$. If the rotation through $`\theta`$ has finite even order $`N`$, then $`N\ge8`$, by inspection of orders two, four and six.

Suppose that five disjoint independent Borel classes $`A_i`$ cover almost all the sphere. We can break ties and delete points outside their respective closed essential supports $`V_i`$. A measurable colouring would also give such classes by taking Borel cores. Use the persistent graph $`G_p`$ of [Pelleriti, Sections 5–6](https://lemmata.iol.berlin/three-space-nine). An edge $`ij`$ means that in every ball about $`p`$ the product area of pairs in classes $`i,j`$ within that ball at distance below $`h`$ fails to be $`o(h^3)`$ as $`h\downarrow0`$. Edge membership is closed in the pole.

We use three facts from the preceding arguments. We specify the changes needed for the sign of $`b`$ and for the angles.

### Palettes

A trace is a joint weak $`L^2`$ limit of the class indicators on circles covered in full length measure with frames tending to the frame at $`p`$ and heights tending to $`b`$. Let $`Q_p(t)`$ be the union of the positive labels of a chosen countable family of traces. Include a trace avoiding both endpoints of each persistent edge, and a trace avoiding each individual label $`i`$ for which $`p\in V_i`$. Then almost everywhere in longitude,

* $`1\le |Q_p(t)|\le2`$, and $`Q_p(t)`$ is contained in no edge of $`G_p`$,
* $`Q_p(t)`$ is disjoint from $`Q_p(t+\theta)`$,
* almost every point on $`C_{y_p(t)}`$ avoids the labels of $`Q_p(t)`$.

For each pair of sufficiently close poles the two palettes are also disjoint along almost every forbidden chord between their circles, on either local longitude branch.

Indeed the [latitude proof](four-space.md#1-the-latitude-at-a-pole) of the avoiding traces uses the Legendre estimate $`|P_l(b)|=O_b(l^{-1/2})`$ for $`|b|\lt1`$. The disjointness and neighbour assertions there use the nonzero longitude derivatives of magnitude $`\rho^2\sin\theta`$ at coincidence, and the absolutely continuous two-step law with height $`b^2+\rho^2\cos s`$. For the size bound, a positive-length set having three fixed labels in its palette would give infinitely many accumulating circles covered almost everywhere by just the same two remaining labels. This is impossible by [compatibility of signs](rotations.md#1-compatibility-between-circles). The first harmonic there is nonzero for $`b\ne0`$, and a semicircle contains pairs separated by any $`0\lt\theta\lt\pi`$. These proofs apply to each finite list. We take countable unions of null sets for our list and for pairs of its traces.

At each pole include a weakly dense sequence from the family of all traces. This is possible by metrizability and separability on bounded subsets for the weak topology here. In particular, if $`X\notin Q_p(t)`$ for almost every $`t`$ in a measurable set $`F`$, then

```math
 \int_F 1_{A_X}\big(sp+\sqrt{1-s^2}\,u(t)\big)\,dt\longrightarrow0
 \tag{1}
```

as $`s\to b`$ through covered heights. Indeed the integral against $`1_F`$ vanishes for every trace by density. A violating sequence would have a joint weakly convergent subsequence defining a trace. Covered heights have full measure by Fubini.

### Coordinates and finiteness

For $`z=p\cos\alpha+u(\phi)\sin\alpha`$ the two incident longitudes satisfying $`z\cdot y_p(t)=b`$ are

```math
 t=\phi-\beta,\quad t'=\phi+\beta,\qquad
 \cos\beta=\frac b\rho\tan(\alpha/2).
 \tag{2}
```

Use $`0\lt\alpha\lt2\arccos|b|`$. Here $`\beta>\pi/2`$ and $`\beta'\ne0`$, so these are local coordinates. For area-almost every such $`z`$ its colour avoids both palettes, by the neighbour assertion, Fubini and change of variables as in [the two-coordinate lemma](sphere.md#2-two-coordinates-from-one-other-pole). In particular $`2\beta`$ tends to $`\pi`$ as $`\alpha\downarrow0`$.

As in [the finiteness argument](rotations.md#2-the-set-of-cyclic-poles-has-only-finitely-many-accumulation-points), triangle poles are finite and the set of poles with cycles has only finitely many accumulation points. To check the transfer, the compatible sign argument uses only the palette rules just given. The two-pole intersection argument uses determinant magnitude $`\rho^2|\sin(t-s)|`$ in the limit. It takes place arbitrarily close to the poles, in the range of (2). The pentagon slicing argument uses precisely these local coordinate charts and the negligible interaction estimates for absent pairs. Neither requires a sign for $`\beta'`$.

### Extracting interfaces

We use the [extraction and isolated-point arguments](rotations.md#4-local-repairs-and-extraction-of-a-cycle) to obtain a pole $`p`$ and a square or pentagon in $`G_p`$, with a compact connected set $`K_{ij}`$ containing $`p`$ and a second point for each cycle edge $`ij`$, such that

```math
 \min_{x\in K_{ij}} |x-z|\lt d\lt\max_{x\in K_{ij}}|x-z|
 \quad\Longrightarrow\quad z\notin V_i\cup V_j .
 \tag{3}
```

The graph may have additional edges. The following checks are important.

* A triangle of interfaces is still impossible. The [two-strip argument](rotations.md#3-no-triangle-of-interfaces) has positive discriminant at $`(b,b)`$ since $`1-3b^2+2b^3=(1-b)^2(1+2b)>0`$. Its mixed derivative stays positive. The alternating sign it would produce has at most six essential discontinuities. Such a sign is impossible for irrational or odd-order steps, by ergodicity of the double step or an odd orbit. For even order a nonempty set of discontinuities invariant by the step must have at least eight members. A sign with none is constant almost everywhere.
* The annular crossing and repair argument, including the local conclusion at an isolated triangle pole, uses only the above finiteness, absence of triangle interfaces, the smoothing and negligible interaction estimates, and topology of graphs. For the diameter estimate after repairs, the measure of centres whose distance-$`d`$ circle hits a cap of radius $`s`$ is $`O_b(s)`$ by the height coordinate. A common small Haar rotation keeps the fractions of the same colour at two points at distance $`d`$ summing to at most one. Thus [the diameter argument](radii.md#1-a-cyclic-pole-with-five-or-four-interfaces) gives $`d+o(1)`$ for components as before.
* **Change to the global contradiction.** We now have $`d>\sqrt2`$, so do not average representatives of the sets. Instead, if every hole could be filled, the positive-coordinate components would give an open cover of multiplicity at most two, with no antipodal pair in a component since $`d\lt2`$. Map the sphere by a subordinate partition of unity into the nerve of a finite subcover. This nerve is a graph. Send each vertex to a representative in the corresponding component. On each edge connect the representatives by paths through a point of intersection, taking each half-path in its respective open component. This uses path connectedness of connected open subsets of the sphere. The composite at $`x`$ belongs to a component containing $`x`$. It avoids $`-x`$ and is homotopic to the identity by normalized straight interpolation. This contradicts factorization through a graph on second homology.

These are all the changes to the extraction. We also record the local conclusion we use below. On a disk with only three available labels and with a triangle pole at its centre, shrink to exclude every other triangle pole. At any sufficiently small fixed scale $`a`$, then at sufficiently small smoothing radius $`h`$, the threshold map on a circle of radius in $`[a,2a]`$ missing the violation caps of the isolated-point construction must extend into the graph. We can take those caps with total radii below $`a/10`$. The map is obtained from the three fractions under Haar rotations of angle below $`h`$ by subtracting $`1/40`$, taking positive parts and normalizing to sum one. The local assertion follows since a sequence of nontrivial loops as in that construction would give triangle interfaces by midpoint crossings.

### Breakpoints

Fix the cycle just obtained. Use only its vertices for the two lists at a longitude $`t`$. Put a label in the plus list if it occurs in positive area arbitrarily close to $`y_p(t)`$ on the side $`p\cdot x>b`$. Use the side $`p\cdot x\lt b`$ for the minus list. Membership is closed. Let $`P`$ consist of the longitudes where a cycle edge meets both lists, including the possibility that the same endpoint belongs to both.

Each edge accounts for at most one point of $`P`$. Indeed at such a point (3) forces $`K_{ij}\subset C_{y_p(t)}`$. A point of this connected set farther from $`y_p(t)`$ than $`d`$ would give strict straddling for all nearby plus points, using also $`p\in K_{ij}`$, and the minus points give the other inequality. For distinct longitudes the two circles are distinct since $`b\ne0`$, so they cannot both contain this infinite set. In particular

```math
 |P|\le\text{length of the cycle}.
 \tag{4}
```

If equality holds, exactly one edge accounts for each point of $`P`$. In this event a label cannot change side across a breakpoint while remaining present on both incident arcs. Its two incident edges would both account for that breakpoint.

## 2. A pentagon would need a consistent choice of side

At a pentagon, almost every palette is a pair of nonadjacent vertices, by escape from each edge. On each open arc of the complement of $`P`$ this is a fixed pair, ordered by its two sides. Here we use [the ordered-pair proof](radii.md#4-a-pentagon-forces-constant-ordered-pairs-on-arcs) and [its extension across isolated triangle poles](rotations.md#5-completing-the-square-and-pentagon-arguments). For clarity, one list has a single vertex and the other has one or two. Off triangle poles there is a unique persistent edge crossing the lists. The endpoints occur on their respective sides, and the area of other labels in a height strip of width $`h`$ is $`o(h)`$ on compact subarcs. At a triangle pole a change of this pair would give a loop going once round the triangle, excluded by the local conclusion of Section 1. All these are local arguments in height and longitude. The strip limits give the two labels in the palette by (1), or by adding the two traces. The size bound excludes any further labels.

Form a graph on the five possible pairs by joining two when a step takes one to the other on a set of positive length. This graph is a subgraph of the disjointness graph of the pairs, itself a five-cycle. It must be the entire five-cycle. Otherwise a bipartition gives a sign alternating almost everywhere under the step and constant almost everywhere on the arcs off $`P`$. It has at most five essential discontinuities, impossible as in Section 1.

Thus there are exactly five arcs, one per pair, and $`|P|=5`$. Write their lengths in circular order as $`l_i`$, subscripts taken modulo five. Every length is at most $`\theta`$ since the step cannot take an arc into itself on positive length.

**No length equals $`\theta`$.** Such an arc would be joined to both adjacent arcs. Its forward translate starts at its right endpoint and has length $`\theta`$. If the following arc were shorter it would also meet the arc two positions on, giving degree at least three. Thus the following arc has length $`\theta`$, and repetition gives $`5\theta=2\pi`$, impossible.

**No adjacent arcs are joined.** Otherwise take them as arcs 0 and 1. Their lengths have sum greater than $`\theta`$, since the angular separation of two points within their union is at most its length, and equality would only reach endpoints. Now 4 is joined to 1, and 0 to 2. For instance the forward distances from 0 to 2 range from $`l_1\lt\theta`$ to $`l_0+l_1+l_2>\theta`$, with both inequalities strict. To complete the five-cycle, 3 must be joined to both 2 and 4. But the preceding argument applied to 2 and 3 also joins 2 to 4, a triangle.

Consequently adjacent arcs in circular order carry intersecting pairs. Each label occurs in two distinct pairs. These cannot be separated by two positions since all pairs two positions apart are joined and hence disjoint. By equality in (4), each label must keep its side on its two consecutive arcs. But on each arc the two labels have opposite sides. The five allowed pairs are the diagonals of a pentagon, themselves forming an odd cycle on the labels. They admit no such two-sided assignment. This excludes the pentagon.

## 3. Only three states at a square

Let the vertices be $`A,B,C,D`$ in cyclic order, with spare label $`X`$. Almost every angular palette has one of the following states, by its size and escape from all four edges.

```math
 D_1=\{A,C\},\qquad D_2=\{B,D\},\qquad
 *\ \text{(any palette containing }X\text{)} .
```

The step must change the state, since two palettes of the same state meet. We prove that the state is constant almost everywhere on each open arc off $`P`$.

At a longitude outside $`P`$ the two lists are disjoint with no edge of the square between them. Either one list is empty, or the two are singletons and opposite vertices. In the former case one side has only $`X`$ almost everywhere in a neighbourhood, giving state $`*`$ there by (1). In the latter case write $`A`$ on the plus side and $`C`$ on the minus side, after relabelling. In a neighbourhood the plus side uses only $`A,X`$ and the minus side only $`C,X`$ up to null sets.

Mark a longitude off $`P`$ by the ordered pair $`(A,C)`$ if it has these two lists and $`AC`$ is an edge of the persistent graph at $`y_p(t)`$. Use the analogous definition for each orientation of either diagonal. Each such mark is relatively closed off $`P`$, by closedness of list and edge membership.

### Away from triangles

At a marked point which is not a triangle pole, $`X`$ cannot occur arbitrarily near in positive area on both sides. If it did, $`AX`$ and $`CX`$ would be persistent by applying the [two-class interaction test](radii.md#4-a-pentagon-forces-constant-ordered-pairs-on-arcs) in small connected half-disks. That test says that a connected open set split into two classes of positive area cannot have $`o(h^3)`$ interaction between them. It follows by mollification of an indicator and vanishing of its distributional gradient.

Thus one side is locally pure, say $`C`$ on the minus side, up to null sets. If $`X`$ is present on the plus side arbitrarily near the point then $`AX`$ is persistent and $`CX`$ is absent. If $`X`$ is locally absent then $`CX`$ is again absent. Shrink to a neighbourhood with $`o(h^3)`$ interaction of $`C,X`$. At every nearby circle point $`AC`$ must be persistent. Otherwise grouping $`A,X`$ against $`C`$ in a small disk would violate the interaction test. Thus the mark is open as well at such points.

On a smaller angular interval the plus strip of height width $`h`$ has area $`o(h)`$ in label $`X`$. Each such point would see area at least a constant times $`h^2`$ of $`C`$ in the minus side at distance $`O(h)`$. Consequently the palette is $`D_1`$ almost everywhere there, by the two side limits and (1). The same conclusions hold with the sides reversed. These strip estimates hold uniformly in the sense of total wrong area $`o(h)`$ on every compact marked subarc avoiding triangle poles, by a finite cover.

On an unmarked open interval where the two lists at its centre are $`A,C`$, shrink about the centre so that $`AC`$ interaction is $`o(h^3)`$. Suppose the palette omits $`X`$ on a positive-length measurable subset $`F`$ of a smaller interval. By (1), integrating in height, the parts over $`F`$ of the plus and minus strips of width $`h`$ have their respective labels $`A,C`$ except for area $`o(h)`$. This contradicts negligible $`AC`$ interaction. Indeed the set of longitude pairs in $`F\times F`$ at separation below $`h`$ has measure $`2h|F|+o(h)`$ by translation continuity. With the two height intervals this gives order $`h^3`$ product area at separation $`O(h)`$, and deleting the wrong points loses only $`o(h^3)`$ since each has at most $`O(h^2)`$ possible partners. Thus the state there is $`*`$ almost everywhere.

Together with the empty-list case and a countable subcover this proves the assertion on each open arc avoiding both $`P`$ and the finitely many triangle poles. Indeed the marks are disjoint and both open and closed there. On an unmarked arc the state is $`*`$ almost everywhere.

### Crossing an isolated triangle pole

Suppose a marked interval ends at a triangle pole $`y`$ off $`P`$. Its mark, say $`(A,C)`$, persists at $`y`$ by closedness. In a disk about $`y`$ the only labels available are $`A,X`$ on the plus side and $`C,X`$ on the minus side. We can exclude all other triangle poles by shrinking, so this is the only cyclic point there. A different mark across $`y`$ is impossible from the lists. Assume for contradiction that the other interval is unmarked. All its points sufficiently near $`y`$ have $`AC`$ absent from their persistent graphs, since if both occur they must be on the indicated sides.

Use circles of radii $`s\in[a,2a]`$ centred at $`y`$, for sufficiently small fixed $`a>0`$. Each crosses $`C_p`$ transversely, at $`z_1(s)`$ on the marked interval and $`z_2(s)`$ on the unmarked interval. As in the [two-crossing construction](rotations.md#5-completing-the-square-and-pentagon-arguments), take short crossing arcs within distance $`Lh`$ of these points, with endpoints whose smoothing caps are wholly on the respective sides. The two remaining arcs have their caps wholly on the plus and minus sides respectively. A fixed large $`L`$ suffices by transversality.

At the first crossing, for all but $`o(1)`$ length of radii the smoothed $`X`$ fraction is below $`1/40`$ throughout the crossing arc. Indeed

```math
 \int_a^{2a} |A_X\cap B(z_1(s),(L+1)h)|\,ds=o(h^2),
```

where the bars denote area. All contributing points are in strips of width $`O(h)`$ on a compact marked subarc and contribute for $`O(h)`$ length of radii. The smoothing density is bounded by $`O(h^{-2})`$. Hence the threshold path there goes from $`A`$ to $`C`$ in their single edge, with pure endpoints, up to reversal.

At the second crossing the threshold map does not use the interior of the $`AC`$ edge, again outside $`o(1)`$ length of radii. Cover the compact crossing locus there by finitely many buffered patches with $`o(h^3)`$ interaction for that pair. A point with both fractions over threshold costs at least a constant times $`h^4`$ in product area within its smoothing ball. A disjoint packing and enlargement covers these violations by balls of total radii $`o(1)`$. The distances from $`y`$ attained by these balls have total length $`o(1)`$.

Choose a radius missing both exceptional sets and the caps of the isolated-point construction of Section 1. On the rest of the loop outside the two crossings, only $`A,X`$ or only $`C,X`$ can occur. Thus outside the first crossing the path returns from $`C`$ to $`A`$ in the two-edge tree through $`X`$. The loop goes once around the triangle, contradicting its extension to the disk in the graph.

This proves the assertion also across triangle poles. It controls the state on an entire arc up to a null set. It does not require a fixed second label in a palette containing $`X`$.

## 4. The square cannot occur

There are at most four arcs by (4). Merge neighbouring arcs with the same state, ignoring endpoints. All three states occur. With just two we would again get an alternating sign with at most four discontinuities, and one is impossible. Each arc has length at most $`\theta`$.

We use two restrictions on the diagonal states.

1. If $`p\in V_X`$, every palette with $`X`$ has a second label almost everywhere, since we included a trace avoiding $`X`$. Group each such palette with the diagonal containing its other label. Within a group every two palettes meet. Thus the groups alternate under the step. This is possible only for finite even order $`N\ge8`$. In that case the group also alternates almost everywhere under rotation by $`2\pi/N`$, since the inverse modulo $`N`$ of the step numerator in lowest terms is odd. Hence **every diagonal arc has length at most $`2\pi/N\le\pi/4`$**.
2. If $`p\notin V_X`$, a neighbourhood of $`p`$ has no $`X`$ in positive area. **Arcs of different diagonals cannot overlap in positive length after a shift of one by $`\pi`$.** Otherwise the same holds for all shifts sufficiently near $`\pi`$, with intersection length bounded below. By (2), at all sufficiently small positive $`\alpha`$ a positive length of directions gives one incident longitude of each diagonal state. Integrating yields a positive-area set near $`p`$ where almost every point must avoid all four square labels. This contradicts coverage.

With **three** arcs, one of each state, the two diagonal arcs have total length at least $`2\pi-\theta>\pi`$. This violates restriction 1 in its case. In the case of restriction 2 these arcs are adjacent with total length greater than $`\pi`$, each shorter than $`\pi`$. Shifting one by $`\pi`$ gives positive overlap with the other, also impossible.

With **four** arcs, exactly one state repeats, in two nonconsecutive positions. Each of the two intervening arcs has length exactly $`\theta`$. Indeed, if such a gap were shorter, the forward distances between points of the repeated arcs across that gap would include $`\theta`$ in their interior. Their supremum is $`2\pi`$ minus the other gap length, which is greater than $`\theta`$. This would join the repeated state to itself.

All four points of $`P`$ are now used and each accounts for just one edge. Arcs of different diagonal states cannot be adjacent. For if the first uses $`A,C`$ on opposite sides and the second $`B,D`$ on opposite sides, both lists at the common endpoint include their respective labels by closedness. The plus label of each pair is adjacent in the square to the minus label of the other pair. Those two distinct edges would both account for the endpoint.

Thus it is $`*`$ that repeats. Each diagonal arc has length $`\theta>\pi/2`$, excluding the case of restriction 1. They overlap after a shift by $`\pi`$ as well. To see this, write them as $`(0,\theta)`$ and $`(\theta+g,2\theta+g)`$ where $`0\lt g\lt2\pi-2\theta`$. Then $`2\theta+g>\pi`$ and $`\theta+g\lt\pi+\theta`$, proving positive overlap with $`(\pi,\pi+\theta)`$. This violates restriction 2.

This rules out the square, completing the lower bound.

## 5. The upper bound

If $`-1/2\lt b\lt-1/3`$, colour by the six faces of a cube projected radially from its centre, giving shared boundaries to the first available face in any fixed order. Each face is contained in a spherical cap of angular radius $`\arccos(1/\sqrt3)`$ about its outward normal, so points of the same label have dot product at least $`2/3-1=-1/3>b`$.

For $`-1/3\le b\lt0`$ use the [classical dodecahedral colouring](radii.md#6-six-colours-suffice-on-the-smaller-spheres). In a projected face of the regular dodecahedron, dot products are at least $`1/3`$, strictly so when either point is not a vertex. Use one colour on each pair of opposite faces. Across opposite faces the products are at most $`-1/3`$, with the same strictness rule. For $`b=-1/3`$ delete the vertices first and then use the eventual colours under small rotations as in that proof, taking the axis through none of the vertices. This assigns every point a Borel colour and preserves the exclusion at every forbidden pair.

## 6. Sources, scope and author audit

12 December 2026 · [Issue 1701](https://github.com/1337isnot1337/solved-conjectures/issues/1701#issuecomment-7649382407) · [Adjacent endpoint question](https://github.com/1337isnot1337/solved-conjectures/issues/1744)

* [Malen, *Measurable Chromatic Number of Spheres*](https://arxiv.org/abs/1412.2091), Theorem 1.1, obtains a lower bound of five for the angles there, including most radii in this range. [Cherkashin and Voronov, Table 1](https://arxiv.org/pdf/2203.08666#page=7), record the six-colour upper bound and the exceptional orthogonal example, as well as the ordinary bounds. We claim no new upper construction. [Simmons](https://doi.org/10.1017/S1446788700019315) credits Straus for the five-colouring at the tangent endpoint.
* The finite [five-chromatic graphs](https://arxiv.org/abs/2106.11824) at special radii, [the restricted-colouring result of Ágoston](https://arxiv.org/abs/2404.14398) and [the small-sphere exact results](https://arxiv.org/abs/2611.38307) have different hypotheses or conclusions. Our result is about **measurable** colourings with no assumptions on the boundaries, including on the smaller of the two icosahedral radii. It leaves open whether five arbitrary colours are possible there.
* [Pelleriti](https://lemmata.iol.berlin/three-space-nine) developed the underlying angular exclusion method. The [earlier proofs in this package](https://github.com/1337isnot1337/solved-conjectures/tree/e08e91b5832cc515c8694d43e07efe633d96a61f/research/three-space-chromatic) deal with $`b>0`$. Here we need the angular and interface lemmas, with the sign and diameter checks in Section 1. The changes of state at a square and the cost of changing side at a pentagon deal with $`b\lt0`$. In particular we do not assume an angular diameter bound below a quarter turn.
* **Scope of the search.** I checked the catalogues and threads of this project, including the related radius and multiple-distance claims. I compared source papers and indexed later work in English and Russian, looking for small radii, five- and six-colour bounds, dodecahedra and icosahedra, measurable unit-chord colourings, the authors and the preprint identifiers. The preceding [source search](radii.md#7-sources-scope-and-author-checks) and [endpoint audit](https://github.com/1337isnot1337/solved-conjectures/blob/a85ed7afbdaf976f3300a12fa4ff9cdced38221f/research/malen-five-sphere/audit.md) describe the venues, including arXiv, DataCite and Zenodo, author and journal pages, Lemmata, OpenAI, the AI result indexes and overlap searches in public work repositories. Several citation queries were sparse or rate-limited. I found no earlier checkable proof of this six-colour lower bound in the stated range. A bounded search cannot establish priority.

Checks made on the argument:

1. In (2) the coordinate range has upper endpoint $`2\arccos |b|`$, and the two longitude roots approach separation $`\pi`$ from the obtuse side. We use overlap on an interval of shifts, so no Fubini assertion is made on a fixed null curve.
2. A missing label in a countable trace family suffices for (1) because of weak density. Mere absence from finitely many selected traces would not justify using whole strips. When passing from strip estimates to an interaction lower bound we restrict the longitude pairs to $`F\times F`$ before deleting wrong points.
3. At an isolated triangle the test on the second crossing needs only the absence of the direct edge, regardless of how often the other two edges are traversed. The first crossing uses the two pure endpoint labels. This distinguishes the strip calculation from an assumed partition into regular regions.
4. Run `python3 -I -O -B verify.py` here. The [finite checks](verify.py) test all 120 permutations of the five pairs under the adjacency implications, all 320 side choices on the surviving ten orders and 18 cyclic words in the three square states with a distinguished starting position. They also check the four choices of orientation at an adjacent change of diagonal. The written proof is independent of these checks.

Author review under the [temporary owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent mathematical review, external refereeing or Lean verification.
