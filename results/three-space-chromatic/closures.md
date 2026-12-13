# A point in six essential colour supports in every unit cube

**Theorem.** Let $`A_1,\ldots,A_9`$ be disjoint Borel sets covering almost all of $`\mathbb R^3`$, each avoiding distance one. Write $`V(p)`$ for the labels with positive volume in every ball about $`p`$. Every closed unit cube contains a point $`p`$ with

```math
 |V(p)|\ge 6.
```

In fact, either the cube has a point with at least seven labels in this sense, or there is a six-label point with the octahedral configuration of Section 6. The [shell argument](seven.md) rules out this octahedral configuration and hence gives seven supports. The arguments below have author review only, without independent review or Lean verification. This is a necessary condition for the [ten-colour problem](https://github.com/1337isnot1337/solved-conjectures/issues/1688). For a hypothetical arbitrary nine-colouring, the theorem concerns the Borel sets given by [Koshelev, Kupavskii and Voronov](https://arxiv.org/abs/2610.18907).

[Pokutta, Section 2](https://lemmata.iol.berlin/three-space-color-bounds) finds a point in four closures and deduces positive-length contact on a common-neighbour circle. Here we use the [six-colour obstruction on the unit sphere](sphere.md), the [fourfold overlap estimate](consequences.md), and the spatial trace and topological methods of [Pelleriti, Sections 2–4](https://lemmata.iol.berlin/three-space-nine). The new ingredients are an isolation argument with two or three centres and a degree argument which produces individual connected crossings for a whole surface of triples. A [finite checker](check_closures.py) tests the nonfaces and the matching colourings in Section 2. Run `python3 -I -O -B check_closures.py` in this directory. The proof does not assume that integral persistence by itself gives connected sets.

## 1. Directions at a point

Retain only the points of each set in its essential support, losing a null set. Let $`p_i^r`$ be the fraction of a radius-$`r`$ ball in colour $`i`$. A nonempty label set $`I`$ persists at $`p`$ if

```math
 \int_B\prod_{i\in I} p_i^r(x)\,dx
```

fails to be $`o(r^2)`$ as $`r\downarrow 0`$ on **every** closed ball $`B`$ of positive radius about $`p`$. The persistent sets form a simplicial complex $`K_p`$ with vertex set $`V(p)`$ by differentiation of volume. The complex has no faces on four vertices by the fourfold estimate. Call $`p`$ critical if there is a nonempty family of distinct triangles of $`K_p`$ in which every used edge is in at least two triangles of the family.

Use the following palette $`P_p(u)`$ at almost every unit direction $`u`$. Take a countable norm-dense subfamily of all joint weak $`L^2`$ limits of the nine indicators on covered unit spheres with centres approaching $`p`$. Covered means covered almost everywhere in surface area. Take the union of the positive coordinates, pointwise, over this subfamily. As in [Section 1 of the projection argument](projections.md), every other such limit uses only these labels almost everywhere. The [spatial trace argument](consequences.md) gives the following facts.

1. On almost every unit chord of the unit sphere the endpoint palettes are disjoint. For almost every independent uniform pair $`u,v`$, the spatial colour of $`p+u+v`$ lies outside $`P_p(u)`$.
2. The palette escapes every face of $`K_p`$ almost everywhere. Indeed the argument giving a trace avoiding a persistent triple applies verbatim to any nonempty persistent face. The product bound uses only that all ball fractions are at most one.
3. For each side of the sphere there is a nonempty subpalette almost everywhere, supported on weak limits from that side. More precisely, for $`r_n\downarrow0`$ take weak shell limits of $`1_{A_i}(p+(1+r_n t)u)`$ on $`-1<t<1`$. Use the positive integrals over $`0<t<1`$ for the outside and $`-1<t<0`$ for the inside. These subpalettes are contained in $`P_p`$ by the translated-ball averaging in [the projection argument](projections.md). An open one-sided neighbourhood forbidden to a colour excludes it from that side's subpalette almost everywhere there, by weak convergence and a countable cover.

We will repeatedly use the following consequence. If we can assign five marks to a set of directions so that equal marks always imply intersecting palettes, the domain has area fraction at most $`1-\eta`$, where $`\eta>0`$ is the [five-colour area gap](consequences.md). The assignments here are Borel after choosing representatives. Disjointness on almost every chord and the small-rotation argument turn the five classes into independent Borel sets up to null sets. The size bound $`|P_p(u)|\le3`$ also follows from item 1, since otherwise the remaining five classes would cover a unit sphere up to zero area. In particular $`K_p`$ cannot have all four triangles of a tetrahedron, by the [tetrahedral exclusion](consequences.md).

## 2. Critical points on at most six labels

Work in a compact region where $`|V(p)|\le6`$ everywhere. We classify the triangle families that can witness criticality. Restrict the graph to their used edges and vertices. Its minimum degree is at least three, since each vertex link has minimum degree two. Every connected component needs at least five vertices by the tetrahedral exclusion. Thus there is a single component.

**Five vertices.** A family on five vertices contains the six triangles of a triangular bipyramid. To see this, start with $`abc`$. For each edge choose another triangle. Two new triangles must have the same fourth vertex, so write them $`abd,acd`$. The third must be $`bce`$, since $`bcd`$ would complete a tetrahedron. The edges $`bd,cd`$ force $`bde,cde`$ respectively by the same exclusion. The poles are $`a,e`$ and the equator is $`b,c,d`$.

If a palette uses only these five labels, it contains both poles or the whole equator, since otherwise it is contained in a triangle. In fact no other vertex belongs to $`V(p)`$. Suppose $`z`$ outside the five is a vertex. Mark by any one of the other three outside labels when possible. In the remaining directions use a pole or equator mark if the whole corresponding group occurs, breaking ties in order. The residual palettes must contain $`z`$ and at least one of the five, since the singleton $`z`$ is a face. Mark by the group of one such label. Palettes receiving the same group mark intersect, including two residual ones which share $`z`$. This gives five marks, impossible.

We now have exactly five vertices. Each of the two groups (the poles, the equator) is contained in the palette on a set of area fraction at least $`\eta`$. Indeed, outside the directions containing one specified group we can use the four outside marks and the other group mark.

**Six vertices, one of degree three.** Write the vertex of degree three as $`v`$. Its three triangles are $`vab,vbc,vca`$. The other triangles on $`ab,bc,ca`$ cannot use the opposite vertex of $`abc`$ by the tetrahedral exclusion. They cannot all use the same vertex, since the bipyramid just proved would exclude the sixth vertex. After relabelling take $`xab,xac,ybc`$. The pairs $`xb,xc`$ need second triangles. The triangle $`xbc`$ would give a bipyramid with poles $`v,x`$, so $`xyb,xyc`$ are required.

On these six labels, every palette must therefore contain one of

```math
 vx,\quad ay,\quad xbc,\quad vy,\quad abc .
```

Indeed these are exactly the minimal nonfaces of the eight displayed triangles. Their disjointness graph is a five-cycle in the displayed order. For each one, its containment in $`P_p`$ occurs on a set of area fraction at least $`\eta`$. On the complement, mark first by any of the three outside labels, then choose a contained remaining nonface and use a bipartition of the remaining path. Equal marks force intersection. The three sets $`vx,ay,abc`$ together cover the six vertices.

**Six vertices, minimum degree at least four.** The missing edges form a matching. If there are at most two missing edges, the disjointness graph on minimal nonfaces of size at most three is bipartite. To see this, colour the missing edges differently. Missing triples can be adjacent to each other only in complementary pairs. Each such triple avoids at most one of the missing edges, and complementary triples cannot both avoid the same edge. Thus the forced colours from the missing edges are compatible and all remaining triples can be coloured. The palette has size at most three almost everywhere by the [sphere bound and trace exclusion](consequences.md), so the two marks and three outside labels would suffice. This is impossible.

There are consequently three disjoint missing pairs. Every used edge has only two available third vertices, so all eight octahedral triangles are present. Each of the three opposite pairs is contained in $`P_p`$ on a set of area fraction at least $`\eta`$, by using the other two pairs and the three outside labels on the complement.

In all cases two or three fixed groups cover $`V(p)`$ and each group occurs together on at least an $`\eta`$ fraction of directions. We only used a subfamily of persistent triangles. Extra persistent faces cannot weaken the conclusions.

## 3. Isolation by transverse intersections

Critical points in this compact region are finite. Otherwise choose distinct critical points converging to $`p`$ with the same vertex set $`V`$ and groups $`G_1,\ldots,G_k`$, $`k=2`$ or $`3`$. Persistence is closed in the base point, by its ball definition. The limit has the same required triangles. In the five-vertex case it cannot have more vertices by Section 2. In the six-vertex case this follows from the regional hypothesis. Consequently some neighbourhood of $`p`$ uses only labels in $`V`$ up to a null set.

Choose $`k`$ distinct points $`q_j`$ of the sequence close to $`p`$. Use directions $`u_j`$ with $`G_j\subset P_{q_j}(u_j)`$. A positive product measure of choices gives a uniformly independent tuple of directions, with a lower bound depending only on $`\eta`$. Indeed after the first choice omit a thin band about any plane containing that vector. If a third choice is needed omit a thin band about the plane spanned by the first two. The excluded area fractions can each be made less than $`\eta/2`$.

For such directions the spheres

```math
 \|z-q_j-u_j\|=1,\qquad 1\le j\le k,
```

intersect near $`p`$. When all $`q_j=p`$, at $`z=p`$ the normals are $`-u_j`$. The implicit function theorem on a finite set of charts for the compact uniformly independent tuples supplies a local solution $`z`$, smoothly depending on the directions and on $`3-k`$ free parameters in an open box. For $`k=3`$ there are no free parameters. Take the points sufficiently close and the boxes small to stay in the chosen neighbourhood, with independent normals.

Here the null sets in the trace exclusion require care. Discard any tuple with $`\|q_i-q_j-u_j\|=1`$ for some $`i\ne j`$. This omits only a null set since the $`q_j`$ are distinct. Now $`z\ne q_j`$, and $`z\ne q_j+2u_j`$ by proximity. The derivative of each equation with respect to its own direction on the sphere is therefore nonzero. In the space of solutions the projection to $`z`$ is a submersion. Indeed for each prescribed infinitesimal change of $`z`$ adjust the directions separately. The projection to $`(u_j,z)`$ on the single incidence manifold $`\|z-q_j-u_j\|=1`$ is also a submersion, by adjusting only the other directions. The manifold has the smooth product coordinates $`(u_j,z-q_j-u_j)`$ of two unit vectors. These projections pull back null sets to null sets by local coordinates and Fubini.

Thus almost every parameter choice in a positive-measure chart uses a point $`z`$ coloured in $`V`$, with the colour outside each $`P_{q_j}(u_j)`$ by Section 1. The groups cover $`V`$, a contradiction.

## 4. A sphere map that cannot be filled

Suppose a closed unit cube has at most six labels in $`V`$ at every point. This hypothesis holds on a slightly larger closed cube too, since the supports are closed and finite in number. By Section 3 the larger cube has only finitely many critical points. Choose a concentric cube $`Q`$ of side $`L>1`$ inside it so that every critical point in $`Q`$ belongs to the original unit cube, with no critical point close to the boundary of $`Q`$. We work with a small buffer around $`Q`$.

Let $`Y`$ be the full two-dimensional skeleton of the simplex on the nine labels. Use the normalized positive parts of $`p_i^h-\alpha`$ as a continuous simplex map at smoothing scale $`h`$, where $`\alpha=1/20`$. We explain the modification of [Pelleriti's cube construction, Section 3](https://lemmata.iol.berlin/three-space-nine), keeping a full annulus around a critical point.

At any fixed centre there is a neighbourhood on which the product integrals for all absent faces are $`o(h^2)`$, since there are only finitely many. Use smaller closed patches inside these neighbourhoods. For any fixed finite collection of patches the points where the map violates the corresponding local complex can be covered by disjoint closed balls, with the violations in their interiors, of total radii $`o(1)`$. Indeed all fractions of an absent face there exceed $`\alpha`$. The $`O(1/h)`$ Lipschitz estimate for the fractions gives a cost at least a constant times $`h^3`$ on a ball of radius proportional to $`h`$ in the larger neighbourhood. A maximal separated set needs $`o(1/h)`$ points. Enlarge to cover strictly, then merge touching balls into containing balls with at most the sum of the two radii until disjoint.

Choose fixed disjoint closed patches about each critical point $`p`$ containing $`\overline B(p,3a)`$ for some small common $`a>0`$, all inside $`Q`$. For each $`n`$ choose $`b_n\downarrow0`$ geometrically, with $`2b_n\lt a`$. Cover the buffered cube outside the balls $`B(p,b_n/2)`$ by finitely many additional patches centred at noncritical points, using interiors for the cover. For this fixed list including the critical patches choose $`h_n\downarrow0`$ so the total exceptional radii are below $`b_n/10`$ and the diameters are below a Lebesgue number of the additional cover on this complement. All balls meeting $`Q`$ are then within the buffer.

For each critical point choose an inner sphere of radius in $`[b_n,2b_n]`$ and an outer one of radius in $`[a,2a]`$ avoiding all exceptional balls. Each ball spoils at most its diameter of possible radii. The unmodified map on the two spheres lies in the realization of $`K_p`$. Outside the inner balls, fill the exceptional balls meeting $`Q`$ with maps to $`Y`$. In fact each such boundary maps into a single noncritical patch's complex. That complex can be reduced to a graph by successive removal of a triangle along an edge it alone contains, since otherwise a critical family would remain. Each removal is a deformation retraction. A sphere map into the resulting graph can be coned to any simplex vertex using at most three positive labels. This gives the required filling with the original boundary values. Outside all these balls and the inner balls the original map already lies in $`Y`$.

For all sufficiently large $`n`$, some inner sphere map cannot extend into $`Y`$ over its ball. Otherwise along a subsequence we would have continuous maps of $`Q`$ to $`Y`$, changed only in balls of summable total radii. Almost every spatial point avoids the unit neighbours of all the changed balls eventually, since a radius-$`s`$ ball has a unit-neighbour shell of volume $`O(s)`$. By the cube-cover theorem, some connected component of a positive coordinate must join opposite faces of $`Q`$ at each scale. Indeed the components give a relatively open cover of multiplicity at most three, and compactness gives a finite subcover. Choose a fixed label along a subsequence. Such a component contains a point outside the changed balls as close as desired to its starting face when $`n`$ is large, by projecting to the axis between the two faces. Pass to a limit of these points on the face. The limit is in the essential support of the label since the original fractions there exceed $`\alpha`$.

Choose a density-one point $`z`$ of this label close enough to the limit to have distance greater than one from the opposite face and less than one from the chosen starting points eventually. Choose it to avoid all late shells. The component crosses distance one from $`z`$ at an unchanged point. The label fractions at the crossing and at $`z`$ in equal balls sum to at most one by translation and unit independence. This contradicts the threshold at the crossing. This reasoning also excludes an empty critical set.

Pass to a subsequence with the same critical point $`p`$. Each annulus between the selected spheres now carries a continuous map to $`Y`$, with unfillable boundary maps and with the original values on the outer sphere.

## 5. From a nonzero degree to directions

The complex $`Y`$ is simply connected, since edge loops can be filled by triangles to a fixed vertex. By the [Hurewicz theorem](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), an unfillable sphere map has nonzero image of the fundamental class in integral second homology. In the cellular chains of this two-dimensional complex this is a unique nonzero two-cycle. Its triangles with nonzero coefficients belong to $`K_p`$ by the outer boundary condition. Every edge of a participating triangle lies in a second participating triangle, since the boundary is zero. Pass to a subsequence with the same set $`\mathcal T`$ of participating triangles.

Fix $`T\in\mathcal T`$. Collapsing the complement of its open triangle to a point gives a map from $`Y`$ to a two-sphere. The degree on the inner boundary is, up to orientation, the coefficient of $`T`$, by the cellular chain map. A connected compact part of the preimage of the triangle barycentre joins the two boundaries of the annulus. Here is the argument. If there were no such part, the compact preimage would split into two disjoint compact sets, one missing the outer boundary, the other missing the inner boundary. This uses that components of compact metric spaces are intersections of their clopen neighbourhoods. Separate each inner contact from all outer contacts by such a neighbourhood, then use compactness. Include the corresponding boundary spheres in the two separated sets. A smooth function zero near the first set and one near the second has a regular level strictly in between. That level, with its induced orientation, is homologous up to sign to the inner boundary in the annulus. But the collapsed map on the level misses the image of the barycentre, so has zero total degree, a contradiction.

Take simultaneous Hausdorff limits of one such crossing per triangle. The limit $`D_T`$ is compact and connected, contains $`p`$ and reaches distance at least $`a`$ from it. It has the exclusion property

```math
 \min_{x\in D_T}\|z-x\|<1\lt\max_{x\in D_T}\|z-x\|
 \quad\Longrightarrow\quad
 T\cap V(z)=\varnothing .
```

Indeed strict crossing persists under Hausdorff approximation. For almost every $`z`$, the crossing of distance one eventually occurs outside all the exceptional balls by summability of their radii. Each label of $`T`$ there has ball fraction above threshold. As in Section 4, $`z`$ cannot be a density-one point of any such label. Strict crossing defines an open set of $`z`$, upgrading the almost-everywhere conclusion to exclusion from the essential supports.

For each $`T`$ choose a limiting unit secant $`w_T`$ of $`D_T`$ at $`p`$. Such a secant exists since $`p`$ is not isolated in $`D_T`$. For a direction $`u`$ outside finitely many great circles, give $`T`$ the sign of $`u\cdot w_T`$. A positive sign gives a point of $`D_T`$ at distance strictly less than one from $`p+u`$, using a sufficiently short secant. Thus on an open neighbourhood of $`p+u`$ on the **outside** of the sphere, the crossing property excludes every label of $`T`$, using $`p`$ as the other witness. A negative sign gives the corresponding **inside** exclusion. These are exclusions on the respective subpalettes of Section 1.

## 6. The octahedral alternative

Consider the graph of the triangles $`\mathcal T`$. At almost every direction choose a label from each side's subpalette. No edge of this graph can contain both choices, since a triangle containing that edge excludes its entire set on one side. No single used vertex can occur on both sides either.

In particular the graph has no four-clique. Otherwise one of the choices would always be outside those four labels and could mark the direction with one of the remaining five. Each vertex has a link of minimum degree two. A vertex of degree three would have a triangular link and give a four-clique. Thus there are at least six vertices, and by hypothesis at most six. On six vertices the missing edges form a matching. If fewer than three edges were missing, we could mark first by one of the three outside labels when chosen, and otherwise by the missing pair of the two choices. Again this would require at most five marks. Hence there are exactly three opposite pairs, with all eight octahedral triangles present.

Label the vertices $`i^+,i^-`$ for $`i=1,2,3`$. Each triangle selects one from each pair, indexed by $`s=(s_1,s_2,s_3)\in\{-1,1\}^3`$. Write $`w_s`$ for its secant. We obtain a measurable six-class assignment on the unit sphere, separating almost every unit chord. Mark by one of the three outside labels if either choice uses one, and otherwise by the index of the opposite pair of choices. Each of these six classes has area fraction at least $`\eta`$, since deleting one leaves five.

For each pair mark $`i`$ its directions necessarily satisfy

```math
 \mathop{\mathrm{sgn}}(u\cdot w_s)=\epsilon s_i
 \quad\text{for all eight }s,\qquad \epsilon\in\{-1,1\}.
```

Here $`\epsilon`$ depends on the direction. Indeed the four triangles containing one chosen vertex all exclude the side opposite that choice, and the other four exclude the other side. In particular, picking one good direction from each of the three pair classes always gives linearly independent vectors. If there were a nonzero linear relation, choose the three signs $`s_i`$ so the dot product of each nonzero term with $`w_s`$ is positive.

This proves the theorem and the claimed alternative. The angular restriction is additional information on a putative octahedral point. The [seven-support proof](seven.md) uses these sign conditions together with the connected crossing sets to rule out this alternative.
