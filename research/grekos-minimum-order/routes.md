# Directed paths with prescribed lengths

Here we strengthen the [short-difference graph](triangles.md) for ordinary sums. The orientation of every triangle must follow the order of its three labels around a circle. This makes the three positive step lengths add to exactly one turn. It removes the freedom to reverse isolated triangles used in the earlier cyclic proof.

Let $`q=t^2`$ with $`t`$ a prime power of characteristic at least seven. Set

```math
J=\lceil q^{1/1000000}\rceil,\qquad k=\lceil q^{1/100}\rceil,\qquad \tau=J^{-1/2}.
```

Divide the oriented circle $`\mathbb R/\mathbb Z`$ into $`J`$ consecutive half-open cells of equal length. A color specifies a cell. Throughout, positions in cells will eventually be distinct.

**Path lemma.** For every sufficiently large such $`t`$ there is a simple graph on $`q+1`$ vertices, of maximum degree $`O(\sqrt q)`$, partitioned on its edges into $`\Theta(q^{3/2})`$ triangles which are all its triangles. A set $`S`$ of $`O(kt)`$ vertices has specified colors. Orient each triangle by increasing circular order. Then the following hold.

1. For all placements respecting these colors, every four-cycle has odd forward parity. In other words, the number of edges agreeing with a traversal is odd.
2. For any ordered pair of distinct nonadjacent endpoints and any choices of their two cells consistent with $`S`$, consider forward distances at least $`\tau`$. If possible, there are at least $`q^{1/125}`$ paths of length three, each with suggested cells for its auxiliary vertices outside $`S`$. The auxiliary vertices are the two internal vertices and the three third vertices completing the edges to triangles. These five are distinct and avoid the endpoints. Their sets are disjoint between the selected paths for this pair and cell choice. For **every** placement in the indicated cells with the stated endpoint distance, each such path goes forward on the three edges and has total length exactly the forward distance.

In property 2 the suggestions are per path. There is no requirement to impose all the suggestions simultaneously. Adjacent endpoints need no suggestions. Both directions are covered along their triangle in one or two forward steps with no extra turn.

## Three tangent lines and three families of points

Use the base graph of [the graph lemma](triangles.md) on the nonisotropic points of the orthogonal plane. Recall that every edge belongs to a unique triangle, there are no four-cycles, and two nonadjacent vertices have $`t+O(1)`$ three-edge paths with three different triangles. For each such ordered pair, a given auxiliary vertex is used in only $`O(1)`$ of these paths. For the two internal points use the projectivity in the earlier proof. For the outer third points use their unique partners on the endpoint perpendicular lines. The middle third point determines the first internal point by common perpendicularity with the first endpoint. None of these third points can equal an endpoint, by nonadjacency and the distinct triangles. Equality of the outer third points costs $`O(1)`$ paths by uniqueness of a common neighbor. The other internal coincidences would repeat a triangle. Discard these exceptions.

Sample $`k`$ independent ordered triples of distinct tangents to the isotropic conic, uniformly. In each triple denote their pairwise intersections by $`A,B,W`$ in order. Each two of these three points thus form a uniform ordered pair of different nonisotropic points on a uniform tangent, as in the [earlier construction](triangles.md). We call all $`3k`$ points centers, and $`A,B`$ the anchors of a triple. Points from a single triple are pairwise nonadjacent and have no common neighbor even two at a time. They are noncollinear. Add the vertex $`*`$ and the triangles $`*,A,B`$ as before.

Here are simultaneous coordinates for one triple. In a basis with form
$`Q(u,v,w)=2uv+w^2`$ we may write

```math
A=(0,0,1),\qquad B=(1,0,1),\qquad W=(0,-2,1).
```

Indeed choose the two isotropic contact points on the tangents through $`A`$ as the first two basis directions, the first on $`AB`$. Scale the form and basis to normalize the indicated terms and the first coordinate of $`B`$. Tangency of $`BW`$ then gives $`W`$ as displayed.

Consider the three lines $`A^\perp,B^\perp,W^\perp`$ restricted to nonisotropic points. They are disjoint. For all parameters $`s\in\mathbb F_t`$ except $`0,1/2`$ the points

```math
x_s=(s,1,0),\quad y_s=(-s,1,-1),\quad z_s=(-s,1,-2s)
```

lie respectively on these lines and form an orthogonal triangle. Direct dot products give the partners in the triangles through the respective centers by the involutions

```math
x_s\longleftrightarrow x_{-s},\qquad
y_s\longleftrightarrow y_{1-s},\qquad
z_s\longleftrightarrow z_{\sigma(s)},\qquad
\sigma(s)=s/(4s-1).
```

Use projective parameters, allowing infinity on the last line. These formulas also describe the existing partners at the exceptional parameters. For the paths $`A,x_s,y_s,B`$ this is the entire list, since the missing $`x_{1/2}`$ would need an isotropic second point. For the other two pairs of centers use the corresponding two of $`x_s,y_s,z_s`$ and discard at most constantly many exceptions, by the common-neighbor property. Thus the three lines control both the outside orientations and the middle orientations.

On the union of the three lines put an auxiliary graph joining partners and joining the three points at each displayed common parameter. It has degree at most three. We use this auxiliary graph only to measure which color choices can interact.

## Simultaneous general position

A crossing is a point lying on lines from two different triples, always restricted to the nonisotropic graph. We can and do choose the centers satisfying the following properties.

* All centers are distinct, no two are adjacent and no three are collinear. In particular no center lies on a chosen perpendicular line and no point lies on three of the lines.
* Within any one auxiliary graph no two distinct crossings have distance at most twelve.

Indeed a center has point probabilities $`O(1/t^2)`$, so the first assertion follows by a union bound, conditioning on two centers in the same triple when necessary. For the second, fix one triple. There are $`O(t)`$ pairs of distinct points to test. Each pair is covered by the lines of any specified one or two other triples with probability $`O(1/t^2)`$. For different triples use independence. For one common line the center would be uniquely determined. For two different lines, condition on the first center after requiring it to lie on the first point's perpendicular. The second center is uniform on the other points of a tangent through that first center, with at most two tangent choices, and the second point's perpendicular is not tangent. This proves the bound. Summing costs $`O(k^3/t)`$.

We give an additional general-position requirement to handle the vertex $`*`$. Fix a nonanchor $`w`$ in the base graph. For either choice of anchor $`a=A_i`$ or $`B_i`$ in a triple indexed by $`i`$, try

```math
*,a,c,w,\qquad c=a^\perp\cap w^\perp,\qquad
h=a^\perp\cap c^\perp,\qquad d=w^\perp\cap c^\perp .
```

Here and below an intersection denotes a projective point. Omit a trial when $`w`$ is in triple $`i`$ as a center, when $`a,w`$ are adjacent or when $`c`$ is isotropic. Only $`O(1)`$ trials are lost, by noncollinearity applied to $`w^\perp`$ and the at most two tangents through $`w`$. In the remaining trials these points and the mate anchor of $`a`$ give five distinct auxiliary vertices avoiding the endpoints. For instance the mate cannot be perpendicular to $`c`$, since it has no common neighbor with $`a`$. The two points $`h,d`$ cannot coincide since $`a,w`$ would both be the common perpendicular of $`c,h`$.

We require that, after discarding only $`O(1)`$ further trials for **each** $`w`$, all the following hold.

1. Neither $`c`$ nor $`h`$ is on any other center's line, except that $`c`$ lies on $`w^\perp`$ if $`w=W_j`$.
2. For $`p=c,h`$, if the corresponding middle triangle exists, its point on $`W_i^\perp`$ is not a crossing.
3. If $`w`$ is not a center, $`d`$ lies on none of the chosen lines.

Here is the uniform counting argument. With $`w`$ fixed, violations involving triple $`i`$ and another triple $`j`$ have probability $`O(1/t)`$ conditionally on either triple. Always skip the explicitly excluded cases. Given $`i`$, use the marginal line probabilities for any specified point. Conversely fix a center $`R`$ of $`j`$. For part 1, with $`R\ne w`$, the condition $`c\perp R`$ puts $`a`$ on the line through $`w,R`$. The condition $`h\perp R`$ gives the nontrivial quadratic

```math
Q(a)(w\cdot R)=(a\cdot w)(a\cdot R)
```

as in the [graph lemma](triangles.md). For $`R=w`$ the second condition is impossible. For part 3 the equation is $`Q(w)(a\cdot R)=(w\cdot a)(w\cdot R)`$, a nontrivial linear condition for $`R\ne w`$. For part 2 first expose $`a`$. The exception $`p=R`$ already costs $`O(1/t)`$ since $`a\perp p`$. Otherwise $`W_i`$ must lie on the line through $`p,R`$, because the tested point is the common perpendicular of $`p,W_i`$. This cannot be a tangent through $`a`$, which would contain two orthogonal nonisotropic points $`a,p`$. Conditional on $`a`$ the required probability is therefore $`O(1/t)`$. Part 3 may involve another center of $`i`$ itself. Condition on $`a`$ and use that $`d^\perp`$ is not tangent. Also $`d\perp a`$ is impossible by $`d\ne h`$.

For fixed $`w`$ make a graph on triple indices for these two-index violations, allowing either order. A specified star of four edges or matching of four edges has probability $`O(t^{-4})`$ by the conditional bounds. Four specified single-index violations have this same bound by independence. Thus the union over all $`w`$ costs $`O(t^2 k^8/t^4)=o(1)`$. Without either pattern the number of edges is bounded since endpoints of a maximal matching cover all edges. This proves the additional requirement.

## Prescribing the colors

Let $`S`$ consist of $`*`$, all centers and all points on the chosen lines. Put $`*`$ in cell zero. Assign the $`A_i`$ evenly among cells from 1 through $`\lfloor J/2\rfloor`$ and the $`B_i`$ evenly among the remaining nonzero cells, up to rounding. Give all $`W_i`$ cell zero. The orientations on the added triangles are thus $`*\to A_i\to B_i\to *`$.

As in the [earlier classification](triangles.md), there are no extra triangles, and the four-cycles are exactly of two types. A cycle through $`*`$ uses two anchors with a common neighbor $`c`$. A cycle missing $`*`$ uses $`A_i B_i`$ and the three-edge path through $`x_s,y_s`$ for some $`i,s`$. To arrange odd parity use the following choices.

* At a crossing $`c`$ of two anchor lines reserve as a pivot its partner on one of the two lines. This lets us set the orientation of that outer triangle and so the parity through $`*`$.
* For each $`z_s`$ that is a crossing reserve $`y_{1-s}`$ of the same triple as a pivot. This lets us set the orientation through $`B_i,y_s`$, determining the required parity for that path.
* At each remaining $`z_s`$, choose its color last to set the orientation of the middle triangle.

The pivots are unshared positions. In one auxiliary graph each pivot is within distance two of its crossing and a crossing requests at most one pivot there. The separation of distinct crossings makes the prescriptions disjoint. A pivot can occur on a neighboring path at the partner parameter, but the middle point of that path is unshared and still free. If the two lines at a crossing are both of type $`W^\perp`$, each of the two auxiliary graphs supplies its own pivot. The cyclic orientation of a triangle can be set either way by putting one free vertex into either of the two arcs between the other vertices.

For precision, the following random procedure keeps enough room for these choices. Call the $`x,y`$ points including their exceptional partners and the crossing points on the $`z`$ lines ordinary color variables, counted once each, apart from pivots. Include any leftover points not used in the middle formulas as ordinary variables too. Use the union of the auxiliary graphs, identifying crossings, so the degree is at most six. Give every ordinary variable an independent uniform trial cell. Retain a proposed color if it is at least 100 cells away in circular distance from all its ordinary neighbors' proposals and the center colors of the lines on which it lies. Recolor the remaining ordinary variables one at a time respecting this same separation from the colors already fixed. Only boundedly many cells are excluded.

Choose each pivot in the required arc, staying at least three cells from its center and all its already colored neighbors. The arc ends are a center and an ordinary vertex separated by at least 100 cells. There are at most six neighbors, so this is possible. For each unshared $`z_s`$ choose a cell strictly between the indicated $`x_s,y_s`$ colors in the required direction. They are separated by at least three cells. For this choice use an independent uniform first proposal and retain it whenever it works. No condition involves both an unshared $`z_s`$ and its partner on the $`W`$ line, apart from the path suggestions to be considered below. The parity requirements now hold identically.

We record a feature of the procedure. A bounded number of ordinary vertices can retain specified cells if adjacent specified colors and relevant center colors are separated by at least 100. It suffices to prescribe the proposals there and at their ordinary neighbors, choosing the latter away from each affected prescribed color. This event is independent of remote recoloring decisions. An unshared $`z_s`$ can retain a specified first proposal if we force the four outer colors at $`x_s,x_{-s},y_s,y_{1-s}`$ so that the parity allows it. Given separated colors for $`x_s,y_s,z_s`$ we can use either free partner to set the parity, provided the two colors at the corresponding anchor edge leave space on both sides. In the applications we can separate prescribed colors from their relevant centers and from each other by at least 1000 before choosing a free partner. Thus we can put that partner on either side while keeping the 100-cell separations. For any such prescriptions involving five points and at most four further ordinary points per point, we may use probability $`J^{-300}`$ as a lower bound. Indeed at most $`25(1+6)+5`$ independent proposals need to be specified.

## Producing paths between base points

Fix allowed endpoint cells, writing $`s_0`$ for the forward distance between their left ends, with a full turn for coinciding cells. When a distance at least $`\tau`$ is possible, $`s_0\ge\tau-1/J`$ and every such distance differs from $`s_0`$ by at most $`1/J`$. Put the internal points at forward distances from the initial cell near $`s_0/3,2s_0/3`$, allowing an error of $`s_0/50`$ each. Put each third point strictly outside the corresponding forward step arc with room for the cell widths. Each choice has a number of usable cells tending to infinity, even after excluding any bounded number of cells with bounded neighborhoods. This ensures the required directions and the exact sum of lengths. We next verify that these requirements have local witnesses in the random procedure.

For fixed nonadjacent base endpoints $`u,v`$ start with the paths in the first section. Discard paths with an auxiliary vertex equal to a center or within auxiliary-graph distance ten of any crossing. This costs $`O(k^2)`$ paths by the bounded use of vertices and the line intersection bound. For the first internal point and its outer partner, both on $`u^\perp`$, discard incidences with any chosen line other than that line itself, and likewise at $`v`$. The cost is $`O(k)`$.

For the middle third point, discard intersections with chosen lines except when the point lies identically on the line as the path varies. This costs $`O(k)`$ again. Indeed for first internal point $`a`$, the second is the common perpendicular of $`a,v`$, so the third is represented by

```math
(a\cdot v)a-Q(a)v.
```

The line test has degree at most two on $`u^\perp`$. At most one line can contain all those points by bounded use. It cannot be $`u^\perp`$ or $`v^\perp`$ by uniqueness of a common perpendicular and nonadjacency.

Thus inside a given triple only one of its lines is used, with one possible exception. If any two of the first, last and middle lines belong to that triple, all three belong to it. For the two endpoint lines this follows directly from the parametrization. Given the first and middle lines, the first internal point determines the middle third point by common perpendicularity with the middle line's center. This determines the second internal point too. The displayed triples already give these points for all but constantly many parameters. Since there are many different second points, their line must be the remaining one. The same argument works starting from the last line.

When only one line in a triple is used, we need at most two partner colors on it. For $`x,y`$ lines they are ordinary. For the $`z`$ line we may need to force both $`z_s,z_{\sigma(s)}`$. Discard the bounded number of exceptional parameters for that line. The four outer inputs for one of these two choices are disjoint from those for the other, since

```math
\sigma(s)\notin\{s,-s,1-s\}
```

away from the exceptional parameters, by the displayed involution. We can assign the four inputs separately for each, using a free partner for the final orientation. This works also when just one middle color on the line is needed.

When a triple supplies all three lines, the endpoints must be $`A,W`$ or $`B,W`$ in some order since $`A,B`$ have been joined. For $`A,W`$ the required five colors are at

```math
x_s,\ x_{-s},\ z_s,\ z_{\sigma(s)},\ y_s .
```

Choose the desired cells in the indicated windows, mutually separated and away from the three centers as above. The unused $`y_{1-s}`$ can set the parity allowing $`z_s`$, and the four separate inputs for $`z_{\sigma(s)}`$ are free. For $`B,W`$ use $`x_{-s}`$ in place of the free $`y_{1-s}`$. The counting argument permits discarding exceptional parameters for all triples at cost $`O(k)`$.

This gives a witness of probability at least $`J^{-300}`$ for each remaining path. The prescribed windows at vertices outside $`S`$ only supply suggested cells and do not cost probability here. The proposals used are within a bounded auxiliary distance of the five auxiliary vertices. Every variable occurs in boundedly many witnesses for these two endpoints, by the bounded degree and the bounded use of each vertex. Greedy selection therefore gives $`\Omega(t)`$ independent witnesses with disjoint auxiliary sets.

## Producing paths at the added point

For $`*\to w`$ with $`w`$ a nonanchor, take the trials $`*,A_i,c,w`$ above with $`A_i`$ in the first internal window. For $`w\to *`$ use the reversed trials with $`B_i`$ in the second internal window. In either direction there are $`\gg k\tau`$ such choices even after the constant number of exclusions, since the required anchor window lies in the appropriate half-circle and contains $`\gg J\tau`$ cells. The edge at $`*`$ already has the required orientation. Its third vertex is the other anchor and needs no further prescription.

The variables at $`c,h`$ on the anchor line are ordinary. Indeed part 1 of the additional requirement excludes a pivot for a cycle through $`*`$ on this partner pair. Part 2 excludes a pivot needed for a crossing middle point on either of the two parameters using these partners. If $`w`$ is not a center, part 3 puts $`d`$ outside the lines and it cannot be a center, since $`c\perp d`$ would contradict part 1 or uniqueness of the triangle on the edge to $`a`$.

It remains to treat $`w=W_j`$. Now $`c`$ is a crossing on $`W_j^\perp`$. Its partner $`d`$ there is unshared by the crossing separation. If $`c=z_s`$ on this line and $`d=z_{\sigma(s)}`$ is a middle point, the four inputs for $`d`$ are ordinary. No other crossing is nearby, and the pivot for $`c`$ itself, if needed, is outside these inputs by the involution calculation. The exceptional parameters on this line cost only $`O(1)`$ trials, since each $`c`$ is perpendicular to at most two anchors, by noncollinearity. Thus we can arrange the desired color of $`d`$ independently of the requested colors at $`c,h`$. Use the same windows and separations as for base paths.

Each of $`c,h,d`$ occurs only boundedly often for a fixed $`w`$. For $`c,h`$ use the anchor count on their perpendiculars, and for $`d`$ recover $`c`$ from $`w,d`$. The anchors themselves are used in only one trial per direction. Again a constant fraction of witnesses are independent with disjoint auxiliary sets.

Finally the mean number of successes in the independent trials is at least a constant times $`k\tau J^{-300}`$ in the smaller case, which exceeds $`2q^{1/125}`$ for sufficiently large $`q`$. The elementary Chernoff lower-tail bound and a union bound over $`O(q^2J^2)`$ endpoint and cell choices prove the path lemma.

The [finite coordinate check](check_routes.py) tests the displayed involutions, orthogonality and exceptional parameters over the prime fields of orders 7 through 97. The proof uses the identities for all the stated fields.
