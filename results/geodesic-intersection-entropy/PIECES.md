# Encoding parts of closed geodesics

OpenAI Codex and Cinna Davis

This argument adapts [Parlier’s inversion words](https://arxiv.org/pdf/2610.32723v1#page=10). Random orientations of **whole** simple curves give a saving in [the count of sparse systems](https://github.com/1337isnot1337/solved-conjectures/blob/bc6391ffc8bc68ad5413395e3ae7c74a504a4b49/results/sparse-curve-systems/UPPER.md). Here two crossing branches can belong to the same curve. We choose orientations and sheets independently for **pieces** of each curve and describe how to reassemble the curves from the code.

## Counting lemma

Fix a compact orientable hyperbolic surface $`X`$ of curvature $`-1`$, closed or with totally geodesic boundary. Put $`q=-\chi(X)>0`$. A multicurve consists of distinct primitive, essential, nonperipheral closed geodesics, with no repetitions even up to reversal. One may specify orientations. Write $`J`$ for the total number of **unordered** transverse parameter pairs, within and between components. Equivalently, $`2J`$ is the current self-intersection.

Fix finitely many closed geodesics on $`X`$, possibly including boundary components, and a constant $`C`$. For $`T\to\infty`$ consider a collection of such multicurves with at most $`o(T)`$ components each, uniformly, and $`J\le U=O(T^2)`$. Suppose from each multicurve one can omit at most $`CT^{7/8}`$ disjoint intervals so that

* each component has some positive length left, and the total length left is at most $`CT^{5/4}`$,
* each omitted interval is homotopic fixing its endpoints to a path of length at most $`C`$, followed by a segment along one of the fixed geodesics of length at most $`CT^2`$ in either direction, then another path of length at most $`C`$.

For a **closed** model assume in addition that either the retained length is $`O(T)`$ or the number of components is $`O(T^{7/8})`$. These alternatives cover respectively the length problem and the problem of counting types of a single curve.

No omissions at all are required if the length bound already holds. Endpoints can be moved a little to avoid any prescribed finite collection of transverse cuts. One may shorten each omission at the ends with a total increase in retained length of at most $`O(T^{7/8})`$, enlarging $`C`$ by a constant. This also allows a positive interval between successive omissions.

**Lemma.** For every fixed positive integer $`d`$ if $`X`$ is closed, and for $`d=1`$ if it has boundary, put

```math
Q=\begin{cases}
dq+1 & \text{if } X \text{ is closed},
\\ q & \text{otherwise}.
\end{cases}
```

The logarithm of the size of the collection is at most

```math
2\pi\sqrt{Q\left(\frac{U}{2d}+O_d(T^{7/4})\right)}+o_d(T).
\tag{1}
```

Thus it is at most $`\pi\sqrt{2qU}+o(T)`$. In fact divide (1) by $`T`$ and use $`U/T^2=O(1)`$. In the closed case take the upper limit of the difference from $`\pi\sqrt{2qU}/T`$ for fixed $`d`$, then let $`d\to\infty`$. All implicit constants may depend on the fixed model and the fixed bounds.

## 1. A trivalent graph upstairs

In the closed case take a connected cyclic cover $`Y\to X`$ of degree $`d`$, using a surjection of the first homology onto the cyclic group of order $`d`$. Triangulate $`Y`$ geodesically with a single vertex $`p`$ off all periodic geodesics. Such points exist since there are only countably many closed geodesics. For the triangulation one can take the Delaunay cells of the orbit of a lift of $`p`$ in the plane and triangulate the polygons by geodesic diagonals, equivariantly. The orbit is uniformly discrete and coarsely dense, the cells are compact and no nonidentity deck transformation stabilizes one. Equivalently, the cells are dual to the translates of the compact Dirichlet polygon about that lift. Triangles and sides here are individually labelled before any identifications.

In the boundary case take $`Y=X`$ and cut along a maximal disjoint collection of pairwise nonparallel essential proper arcs, tightened perpendicular to the boundary. This is the usual decomposition into right-angled hexagons. One can first collapse each boundary to an ideal vertex and take an ideal triangulation, allowing side identifications. On returning to geodesic boundary the perpendicular arcs stay disjoint by the bigon criterion, and each hexagon has three paired sides and three boundary intervals.

The trivalent dual graph is a spine of $`Y\setminus\{p\}`$ in the first case, of $`Y`$ in the second. Its cyclic orders of incident half-edges come from the surface orientation. Its Euler characteristic is $`-Q`$, so it has $`6Q`$ directed edges. All full lifted geodesics cross the paired sides transversely, away from vertices. In the closed case coincidence along a side would force passage through $`p`$. In the boundary case a perpendicular side ends on the boundary. The periodic edge words read by the geodesics are reduced, since a straight line in a convex lifted cell cannot exit across the side through which it entered. A geodesic interval of length $`a`$ has $`O_d(1+a)`$ side occurrences. Subdivide it and the finitely many sides into arcs much shorter than the injectivity radius, using the double in the boundary case. Each such pair has at most one transverse meeting by lifting a small ball.

Always take the complete preimage of the parametrizing circles when referring to **full** lifted curves. Each circular component is primitive in $`Y`$. Indeed, on one trip around a base curve its sheets are permuted, and the first return to the chosen sheet gives the least possible period upstairs since the base orbit is primitive. Distinct components have distinct geodesic images, by the uniqueness of an oriented orbit from its tangent and the distinctness condition downstairs. Primitivity and distinctness persist on deleting $`p`$.

## 2. Pieces and lists

Call any whole uncut component of length at most $`T^{1/2}`$ a short component. Split all other retained intervals or whole curves into **linear** pieces of length at most $`T^{1/2}`$. There are $`O(T^{7/8}+T^{5/4-1/2})=O(T^{7/8})`$ ordinary linear pieces, excluding the short components. Take cuts away from all projected sides. The number of pieces counting cyclic ones too is $`o(T)`$.

For each piece choose independently and uniformly a direction of travel and one of the $`d`$ sheets over a predetermined point on the piece. On a short component fix the point off all projected sides. If $`d=1`$ keep such a component cyclic. If $`d>1`$, use a linear piece with a break there even if the chosen lift happens to close. In either case the choice of a sheet refers to just one turn around the base component.

In the chosen direction and sheet, extend each piece all the way to a doubly infinite geodesic. Only record the occurrences of directed edges **on the piece**, but order them using the **full** forward continuations. For each directed edge $`e`$ this gives a single list. To see the order, lift $`e`$ to the universal covering tree of the spine. Order all forward ends from one side to the other by the cyclic order of the thickened tree, with transverse order consistently given by the surface orientation and direction of travel.

There are no ties. A periodic forward word determines the entire periodic two-sided word. Equality would give the same oriented full lifted primitive cycle with the same marked occurrence, hence the same projected base parameter modulo its primitive period. A base parameter is used only once. In this discussion a periodic word and its reversal cannot describe the same marked oriented line. A deck transformation reversing an axis would fix a point, which is impossible.

At each position write a bit specifying which of the two nonbacktracking predecessor branches is taken. Label the branches so that without crossings the incoming bundles would appear in the order zero then one. At the first occurrence on a linear piece mark a missing predecessor instead of writing a bit. At the last occurrence mark a terminal, retaining its bit unless it is also first. For each edge the bits remaining after skipping the missing predecessors form a binary word. An inversion is a one before a zero.

## 3. Recovering the paths at low cost

The bit words, their lists of missing positions and the terminal marks recover the linear paths and cyclic words. On a directed edge $`e`$, remove the terminals temporarily. For either possible successor $`f`$ the occurrences continuing to $`f`$ form a block. The order of the two blocks is prescribed by the forward order at the vertex. The size of the block for $`f`$ is the number of noninitial positions on the list for $`f`$ with predecessor $`e`$. Match that block in order to those positions. Forward order on a shared branch is preserved under this move, since the surface is oriented and the transverse order follows the direction of travel. This recovers all successor links. Pieces with no side crossings can be represented by the label of their one cell, using a separate list. No full nontrivial component has an empty word.

There are $`O_d(T^{5/4})`$ positions altogether, by the side-crossing estimate. The ordinary linear pieces cost $`O_d(T^{7/8}\log T)=o_d(T)`$ bits in marks, order, grouping into components and possible reversal. To identify these pieces among all recovered paths one can just give a starting position for each, or its separate index for an empty path. All unselected paths describe short components, each to be closed on its own. No permutation of these is needed.

For $`d=1`$, short components already give cycles without marks. For $`d>1`$, their endpoint marks cost $`o_d(T)`$ bits under either extra hypothesis. With only $`O(T^{7/8})`$ components use the preceding crude estimate. If retained length is $`O(T)`$, there are $`O_d(T)`$ positions and $`o(T)`$ initial and terminal marks. Specify the two subsets by binomial coefficients, since $`\log\binom{N}{m}\le m\log(eN/m)=o(T)`$ for $`N=O_d(T)`$ and $`m=o(T)`$. The numbers of positions and marks on the fixed finite edge set cost only $`O_d(\log T)`$ bits. One bit per short component suffices to restore its original orientation.

It remains to recover the projected free homotopy classes. Take a compact reference lift of each labelled cell in the hyperbolic plane, using the convex universal cover in the boundary case. The cells come from $`Y`$, but we use the deck group for $`X`$. Following a word tracks the lifts of the successive cells by their paired sides. At a join in $`X`$, record the relative deck transformation placing the next initial cell relative to the preceding last cell. Without an omission the two must meet, so only finitely many transformations can occur by proper discontinuity. This applies also to the closure of a single linear path. A cyclic word on the spine already specifies its free class.

At a join across an omission the number of choices is $`O_d(1+T^2)`$. In fact choose a lift of the relevant fixed geodesic and one compact fundamental segment on it. Translate its starting segment to be within distance $`C`$ of the last cell. There are only finitely many possibilities. The endpoint lies on a translate shifted along the same line by an integer of absolute value $`O(1+T^2)`$, with the next initial cell within distance $`C`$ of that translate. After undoing the shift there are again just finitely many choices. The same reasoning works if part of a fundamental segment suffices.

These data determine the deck product around each component and hence the free homotopy class. Indeed the actual joins give such transformations, and each cell is simply connected before projection. Tracking around one period takes the starting cell to its image under the deck element of the loop. A different initial lift conjugates that element. In particular, no choice of actual endpoint coordinates remains to be counted. The total cost apart from the bit words is $`o_d(T)`$.

## 4. Charging inversions

Use full lifted curves for this argument. Count unordered pairs of parameters, including separate pairs at a multiple point. There are exactly $`dJ`$ crossings in the full preimage in $`Y`$, since each crossing has one lift over each sheet and the cover is locally isometric. The curves realize their geometric intersections there. In the closed case they still realize the same numbers on deleting $`p`$ because all avoid $`p`$ and filling can only decrease minima.

Here are details of the topological interpretation of the lists. Thicken the spine to a compact surface with geodesic boundary using an auxiliary hyperbolic metric. Its universal cover is convex in the plane and the lifted graph is an embedded tree with a compact quotient. The tree and the convex cover are quasi-isometric via the inclusion, for instance by the cocompact action on both. Tree ends thus occur on the ideal circle in their ribbon order. One can also see the order by separating three rays into the branches of a finite tripod and using disjointness of their infinite tails. Geodesic representatives of the periodic lines meet exactly for alternating ends.

Orbits of pairs of crossing axes give the unordered transverse parameter pairs on these representatives. For two branches of the same component one also takes the quotient by swapping the branches. This is the usual lift description of geometric intersection. Alternation forces a crossing for every choice of representatives and geodesic axes meet at most once. Consequently the total number of such orbits is $`dJ`$, by minimality just proved. It is the number that matters here. A crossing need not lie on the short pieces whose occurrences record it.

An inversion involves lines entering a common directed edge from different branches with their forward ends in the reverse order. Their ends alternate. The edge is the **first** of the common segment of the two full tree lines in that direction. This segment is connected and finite, since crossing lines have four distinct ends. Thus each unoriented crossing orbit gives at most **two** candidate pairs of directed marked occurrences, one for each common travel direction. For each direction the two positions on the full lifted cycles are determined up to the periods of those cycles. Changing the simultaneous lift changes neither position. Restricting the edge lists to selected pieces or skipping missing predecessors cannot introduce other inversions, since the relative forward order uses the entire continuations. This is the point at which we use [Parlier’s crossing interpretation](https://arxiv.org/pdf/2610.32723v1#page=12).

Each candidate position specifies its projected parameter, a direction there and a particular point of the fiber. In two different pieces the probability of selecting both prescribed directions and both prescribed sheets is $`1/(4d^2)`$. Following the chosen lift from a fixed reference parameter to the specified parameter transports the uniform distribution bijectively, also when the orientation is reversed. The projected pieces containing the two positions are fixed in advance. Thus the expected number of inversions **between** pieces is at most

```math
(dJ)\cdot 2\cdot\frac{1}{4d^2}=\frac{J}{2d}.
```

For inversions within a piece of length $`a`$, simply count pairs of side occurrences. The total is bounded deterministically by

```math
O_d\left(\sum_{\text{pieces}}(1+a)^2\right)
=O_d\left(T^{1/2}\cdot T^{5/4}\right)=O_d(T^{7/4}).
```

This also covers cyclic pieces. There is therefore an assignment of sheets and directions with total inversion count at most $`B=U/(2d)+O_d(T^{7/4})`$.

## 5. Counting the bit words

The counts of ones and zeros at every directed edge cost $`O_d(\log T)`$ bits. With these counts fixed, a binary word is determined by the nonincreasing list giving, for every one, the number of zeros to its right. Ignore trailing zeros, which can be restored from the counts. This is a partition of the inversion count. For $`6Q`$ partitions of total size at most $`B`$, the number of choices is at most

```math
e^{uB}\prod_{k\ge1}(1-e^{-uk})^{-6Q}
\le \exp(uB+Q\pi^2/u),\qquad u>0.
```

Indeed, expand the logarithm of the product and use

```math
6Q\sum_{j\ge1}\frac{1}{j(e^{uj}-1)}
\le\frac{6Q}{u}\sum_{j\ge1}\frac{1}{j^2}.
```

Minimizing gives $`\exp(2\pi\sqrt{QB})`$, with the zero case by a limit. For each multicurve use one favorable assignment. The decoding shows that two different multicurves cannot share the same complete code. Adding the $`o_d(T)`$ cost from §3 proves (1), with natural logarithms.
