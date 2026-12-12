# Seven essential supports in every unit cube

**Theorem.** Suppose nine disjoint Borel sets in Euclidean three-space cover almost all of space and each avoids distance one. In every closed unit cube there is a point at which at least **seven** of the sets have positive volume in every neighbourhood.

We prove this by ruling out the octahedral alternative of [the six-support theorem](closures.md). We retain its notation for the essential support labels $`V(z)`$, the persistent complex $`K_z`$, the spherical palette and the six-colour obstruction. In particular a persistent triple at $`z`$ gives a measurable trace on the unit sphere about $`z`$ avoiding its three labels. On almost every unit chord the endpoint palettes of the trace are disjoint.

The new argument is local to a thin shell about a putative octahedral point. Its six labels have restrictions on which side of the sphere they can occupy. Where the masses on the two sides balance, we can discard the labels from one side. This leaves a cover of multiplicity at most two except at a few points. We bound the number of those points by twelve and show that twelve cannot suffice.

This is a necessary condition for a nine-class covering. The [ten-colour question](https://github.com/1337isnot1337/solved-conjectures/issues/1688) remains open. The proof uses the hypotheses on the whole space even when the conclusion is stated for one cube.

## 1. Geometry of the octahedral alternative

Translate the octahedral point to the origin. Write $`F`$ for the three labels outside the octahedron. Write $`i^\pm`$, $`1\le i\le3`$, for its six vertices, and $`T_s`$ for the triangle selecting one vertex in each pair according to $`s\in\{-1,1\}^3`$. The following are the properties obtained in [Sections 5–6 of the six-support proof](closures.md).

* Each triangle has a compact connected crossing set $`D_s`$ containing the origin and another point, with a limiting unit secant $`w_s`$ at the origin. Whenever the distances from $`z`$ to $`D_s`$ strictly straddle one, $`V(z)`$ misses the entire triangle $`T_s`$.
* There are directions $`u_1,u_2,u_3`$ such that, after reversing individual directions if needed,

```math
 \mathop{\mathrm{sgn}}(u_i\cdot w_s)=s_i\qquad(1\le i\le3,\ \text{all }s).
 \tag{1}
```

We only use these properties of the configuration. In particular we do not assume any bound on the number of supports meeting near its unit sphere $`S`$.

**One side per vertex.** The four secants for triangles containing any fixed vertex span three-space. Indeed the three $`u_i`$ are independent, since in any nontrivial relation we could choose the signs in (1) to make all nonzero terms positive after taking a dot product. For the four secants in question and their negatives all eight sign strings occur. Expanding any nonzero vector in the basis $`u_i`$ therefore shows that it cannot be orthogonal to all four.

Fix $`v\in S`$. If $`v\cdot w_s>0`$, some point of $`D_s`$ is strictly closer than one to $`v`$, by taking a short secant. Thus on a neighbourhood of $`v`$ **outside** $`S`$ the triangle is excluded by straddling, using the origin. A negative dot product excludes it **inside**. The spanning assertion shows that in some neighbourhood of $`v`$ each octahedral label is excluded on at least one side. These statements concern essential supports. We may discard the null set of points of the classes outside their own essential supports, and also $`S`$ itself.

**A finite set of exceptions.** At $`v`$ list the octahedral labels which occur in positive volume arbitrarily near $`v`$ on the outside and on the inside respectively. These lists are disjoint. Shrinking a neighbourhood leaves only the listed labels on the respective sides, apart from $`F`$ and null sets.

Suppose adjacent octahedral vertices $`j,l`$ occur on opposite lists. For either of the two triangles containing this edge, its whole crossing set must lie on the unit sphere about $`v`$. In fact an outside approach with one vertex implies $`\|v-x\|\ge1`$ for all $`x\in D_s`$, by the same straddling argument. The inside approach gives the reverse inequality. In particular $`v`$ is perpendicular to both corresponding secants. These are independent by (1), since their sign strings are neither equal nor opposite. Hence $`v`$ has at most two possibilities, antipodal to one another. Both cannot work, since the two unit spheres about antipodes have only the origin in common.

Let $`P`$ be the set of all points with such an edge. There are twelve edges, so $`|P|\le12`$. Away from $`P`$ the local possibilities are as follows.

* **A.** At least one side has only the three labels of $`F`$.
* **B.** The two lists consist of one opposite pair, one vertex on each side. Indeed each vertex has just one non-neighbour among the other five. In an open patch in space there are then at most five labels in all, namely $`F`$ and the pair.

## 2. The three outside labels cannot persist together on the sphere

Suppose $`F\in K_v`$ for $`v\in S`$. Take a spherical trace about $`v`$ missing $`F`$. An open spatial exclusion of a label excludes it from the trace almost everywhere on the open patch in question. Indeed nearby covered spheres have the same exclusion on compact subpatches, and we pass to the weak limit.

The two unit spheres meet transversely in the circle

```math
 C=\{x\in S:x\cdot v=1/2\},
```

of radius $`\sqrt3/2`$. At every point $`x`$ of $`C`$ away from the finitely many zeros of $`x\cdot w_s`$, both sides of $`S`$ must allow at least one octahedral label under the sign exclusions. Otherwise an open patch on the sphere about $`v`$ has none of the six available labels. The two allowed labels must be opposite, since every triangle excludes one side and every two nonopposite vertices share a triangle. Thus there is just one possibility per side, and the signs are

```math
 \mathop{\mathrm{sgn}}(x\cdot w_s)=\epsilon s_i\quad\text{for all }s
```

for some $`i`$ and $`\epsilon=\pm1`$. This pair of choices specifies both allowed labels in order.

Inspect just the four triangles with $`s_1=1`$. The six possible sign strings on these four positions are distinct, and any two differ in at least two positions. The four planes cut $`C`$ in at most eight incidences in all, since its plane misses the origin. Each change of the ordered choice requires at least two simultaneous incidences. Therefore there is an arc of angular length at least $`\pi/2`$ on which the ordered choice is fixed except possibly at the finitely many zeros.

The step for a unit chord on $`C`$ is $`\arccos(1/3)<\pi/2`$. Take two regular points of this arc at that step in its interior. On the sphere about $`v`$ move to a nearby parallel circle on the outside of $`S`$. Its unit step changes continuously, so a unit chord there still has its ends in the two open patches with the same forced outside label. This gives a positive measure of unit chords of the sphere about $`v`$ with both endpoints forced to that label, by openness in the chord space. This contradicts trace disjointness. We have proved $`F\notin K_v`$ for every $`v\in S`$.

## 3. Repairing a patch with five labels

Here we spell out a local use of the [isolation and degree arguments](closures.md). As there, use a continuous simplex map given by the normalized positive parts of radius-$`h`$ ball fractions above $`\alpha=1/20`$. For a finite list of small closed patches, each lying in a neighbourhood with negligible product integral for all faces absent from the complex at its centre, the violations are contained in the interiors of disjoint balls of total radii $`o(1)`$. Recall the estimate. A violation costs a constant times $`h^3`$ on a ball of radius proportional to $`h`$, by the Lipschitz bound on the fractions. The available integral is $`o(h^2)`$ for each absent face. Take a maximal disjoint subfamily, enlarge and merge touching balls. We always work inside buffered patches. We fix a finite list before taking $`h`$ small.

In a patch of type B keep the five labels of Section 1 with the specified sides for its two octahedral vertices. Let $`Y_5`$ be the two-dimensional skeleton on these labels with the open triangle $`F`$ removed. This complex is simply connected. A loop can be made into an edge loop and coned to either of the two vertices outside $`F`$. In particular no triangle of the cone needs the missing face.

At noncritical points, meaning points with no nonempty family of triangles in which each used edge is repeated, the local persistent complex retracts to a graph by free-edge collapses. A two-sphere mapping into this complex can be filled there, since a graph has zero second homotopy group. By Section 2 and closedness of persistence we can keep the whole patch free of the persistent face $`F`$. There are no persistent faces of size four. Thus the fillings take values in $`Y_5`$.

The critical points are locally finite here by [Sections 2–3 of the six-support proof](closures.md), since all nearby points have at most five labels. At an isolated critical point $`z`$ on $`S`$ we may replace a whole small ball by a map into $`Y_5`$ as follows.

Choose a fixed closed neighbourhood of $`z`$ in the patch, without another critical point, with the negligible estimates for the faces absent at $`z`$. For a sequence $`b\downarrow0`$ add a finite cover by noncritical patches off the radius-$`b/2`$ ball. Choose $`h`$ so small that the exceptional balls have total radii less than $`b/10`$ and are small enough to use a single noncritical patch wherever needed outside radius $`b`$. Take an inner sphere at a radius between $`b`$ and $`2b`$ and an outer sphere in a fixed positive band within the neighbourhood, missing all exceptional balls. Fill exceptional balls between the spheres using the noncritical patches. We have a map of the annulus into $`Y_5`$.

If the inner boundary were unfillable in $`Y_5`$ infinitely often, the degree argument of [Section 5](closures.md) would give a nonzero two-cycle with connected crossings for its participating triangles. In detail, simple connectivity and the Hurewicz theorem detect nonextendibility in second homology. There are no three-cells, and we can fix the nonzero faces along a subsequence. Collapsing off each open face gives nonzero degree on each boundary, so its barycentre fibre contains a compact connected crossing. Use a subsequence with summable $`b`$. The Hausdorff limits have the straddling exclusion, since the spherical shells of unit neighbours of the changed balls have summable volumes. The argument uses only this annulus and the original covering of space.

The graph of the participating triangles has no four-clique. Indeed at almost every unit direction from $`z`$, one can choose a label on each side of the sphere from the subpalettes in [Section 1](closures.md). Each participating triangle excludes its labels on one side by a limiting secant. Thus both choices cannot lie in a four-clique, even if they are equal. Selecting a choice outside that clique would give five marks on the unit sphere, contrary to the [sphere theorem](sphere.md) and chord disjointness.

On the other hand, a nonzero two-cycle needs a second face on every used edge. In its graph each vertex has a link of minimum degree at least two. A degree-three vertex gives a triangle in that link and hence a four-clique. With at most five vertices, minimum degree at least four would give a complete graph. This contradiction proves the required extendibility for all sufficiently late stages. For any fixed finite collection of such points the construction works simultaneously, by taking disjoint neighbourhoods and a common sequence of scales.

## 4. A separating set with a cover of multiplicity two away from the exceptions

Split each octahedral label into two formal labels according to the side of $`S`$ on which the point lies. The side is denoted by “out” or “in”, independently of the sign used to name an octahedral vertex. Leave the three labels of $`F`$ unsplit. Smooth the resulting fifteen labels at threshold $`1/20`$. There is always a positive denominator. In each patch of type B, the split and ordinary maps agree after the fixed renaming, with $`h`$ small compared with the patch buffer.

Fix a sequence of radii $`\epsilon_n\downarrow0`$ for disjoint balls about the points of $`P`$. We will only need the patch conditions outside their interiors. At each stage cover the compact part of $`S`$ at distance at least $`\epsilon_n/2`$ from $`P`$ by finitely many open patches of types A and B with buffers as above. In a type A patch the only forbidden face we check is $`F`$. In type B we check the full local complex.

We give the scale choices to account for possible extra critical points as $`n`$ varies.

1. Use closed subpatches with interiors still covering the compact part. The critical points on $`S`$ in the closed type B subpatches are a finite set. Choose disjoint neighbourhoods in their respective buffered type B patches and prepare the inner balls from Section 3. There are only finitely many other critical points in the closed type B subpatches and we can keep them off the thin shell.
2. Choose $`\tau_n>0`$ tending to zero, less than $`1/80`$ and much smaller than $`\epsilon_n`$, so the closed shell $`|\|x\|-1|\le 3\tau_n`$ outside the radius-$`\epsilon_n`$ balls lies in the patch interiors. Choose the inner scale $`b`$ in Section 3 small compared with $`\tau_n`$. Off those inner neighbourhoods add the finite noncritical subcovers in type B. Use the exceptional-ball estimate for the whole finite list at once. In particular whenever we need a boundary to lie in a single patch, we take the exceptional diameters below a Lebesgue number for the relevant cover.
3. Decrease $`h=h_n`$ sufficiently, with $`h_n<\tau_n/10`$. Perform the fillings of Section 3 at the critical points and fill the remaining exceptional balls meeting the portion of shell $`|\|x\|-1|\le2\tau_n`$ outside the radius-$`\epsilon_n`$ balls. A noncritical type B boundary can be filled in its local complex. For type A cone the boundary to one formal octahedral vertex on the allowed side, choosing either side if both have only $`F`$. This introduces no triple $`F`$. The cone need not belong to a two-dimensional complex. It uses at most one side of the octahedral labels. The auxiliary annuli of Section 3 only serve to certify the core fillings. Other small balls in the working shell can use either available type of repair. All repairs can be confined to disjoint balls of total radii less than $`\min(2^{-n},\tau_n/10)`$, by taking a sufficiently late stage for the finitely many core fillings and then using the small exceptional balls outside the cores. Balls inside cores are subsumed by the core repairs.
4. Choose $`t_n\in[\tau_n,2\tau_n]`$ such that neither boundary sphere of the shell of half-width $`t_n`$ meets a repair ball. Each ball excludes at most twice its radius of widths. Leave the original map wherever no repair was made, including in the portion near $`P`$ where no patch condition is needed.

Write $`b_l(x)`$ for the continuous repaired simplex coordinates. Write $`U,W`$ for the sums of the out and in coordinates respectively. In the shell of half-width $`t_n`$ let

```math
 f(x)=\|x\|-1+U(x)-W(x),\qquad Z_n=\{x:f(x)=0\}.
```

On the outer boundary $`W=0`$ and on the inner boundary $`U=0`$, by the choice of smoothing radius and the absence of repairs there. Hence $`f`$ has opposite strict signs on the two boundaries.

On $`Z_n`$ we have $`|U-W|\le t_n`$. Keep only the three coordinates from $`F`$ and the out coordinates. Their sum is at least $`(1-t_n)/2`$. Outside the open exception balls about $`P`$, at most two retained coordinates exceed $`1/20`$.

* In type A only one side is used, so the octahedral mass is at most $`t_n`$ and the three coordinates of $`F`$ cannot all be positive.
* In type B the same reasoning works when at most one side is used. If both sides are used, there are at most three positive coordinates and we discard at least one.

These conclusions apply also on the repair balls by the type of filling used there. At least one retained coordinate exceeds $`1/20`$ since there are nine retained coordinates. By compactness there is an open neighbourhood of

```math
 Y_n=Z_n\setminus\bigcup_{z\in P} B(z,\epsilon_n)
```

in the open shell in which at most two retained coordinates exceed $`1/16`$. The balls removed here are open. Use the connected components of those strict superlevel sets within this neighbourhood. They are open. They cover $`Y_n`$ because the seven coordinates outside the two largest sum to at most $`7/20`$. Thus the largest is at least $`((1-t_n)/2-7/20)/2>1/16`$.

**Diameter control.** These components have diameters at most $`1+o(1)`$ uniformly. Outside the repair balls membership implies an original ball fraction above $`1/20`$ for the corresponding physical colour. Suppose components of one colour span $`1+\delta`$ for some fixed $`\delta>0`$ along a subsequence. We can move the ends off repair balls by $`o(1)`$ using connectedness and the vanishing total diameters. A subsequential limit of the first ends belongs to the essential support of that colour. Choose a nearby density-one point $`z`$ of that colour, within $`\min(\delta/4,1/4)`$ of the limit, whose unit sphere avoids all sufficiently late repairs. This is possible since the volume of the unit-neighbour shell of a radius-$`s`$ ball is $`O(s)`$ and the radii are summable. By connectedness the component meets that unit sphere, at an unrepaired point. The original fractions of the colour there and at $`z`$ sum to at most one by translating both points by a common uniform vector in the radius-$`h_n`$ ball. This contradicts differentiation at $`z`$.

## 5. Why the exceptional points would have to surround a large ball

Choose a finite subcover of $`Y_n`$ by these components and a subordinate partition of unity. Its nerve map takes values in a graph. We realize that graph in three-space with one subdivision per edge.

* For each component used, take a point of it as its representative. If it meets $`Y_n`$ within $`2\epsilon_n`$ of a point of $`P`$, take such a point of $`P`$ itself as representative instead.
* Do the same for the intersection of any two components meeting on $`Y_n`$. Use that representative for the subdivision point of their edge. Map each half-edge linearly.

Every chosen representative is within $`2\epsilon_n`$ of the set it represents. Thus at any $`x\in Y_n`$ the image is a convex combination of at most two representatives at distance at most $`1+o(1)`$ from $`x`$ and from one another. For the mutual distance it matters that each half-edge uses representatives from **one component** up to the vanishing errors. Two representatives of merely intersecting components could be farther apart.

In the collar $`\epsilon_n\le\|x-z\|\le 2\epsilon_n`$ about each $`z\in P`$, linearly interpolate this image to $`z`$ as the radius decreases, and use $`z`$ on the rest of $`Z_n`$ inside. Use closed collars for the representative priority rule above, and take $`n`$ large enough for the collars to be disjoint. All representatives active in such an interpolation belong to $`P`$. Each interpolated image lies in a triangle on $`P`$, possibly degenerate, with all sides at most $`1+o(1)`$. Every vertex used is within $`1+o(1)`$ of $`x`$ and has norm tending uniformly to one. Since $`\|x\|\to1`$ uniformly, the dot product of the image with $`x`$ is positive for large $`n`$. Normalize to a map $`g_n:Z_n\to S`$.

**This map is onto.** Otherwise extend its three coordinates continuously to the shell by the Tietze extension theorem. In an open neighbourhood of $`Z_n`$ the extension still has positive dot product with position and its normalization misses some fixed direction, by compactness. Inside this neighbourhood is a smooth oriented closed surface homologous in the shell to the inner sphere. Indeed approximate $`f`$ uniformly by a smooth function and take a sufficiently small regular value, keeping the strict boundary signs and placing the entire level inside the neighbourhood. The sublevel set gives the homology, with the orientation chosen accordingly. On this surface the normalized extension is homotopic to radial projection by straight interpolation followed by normalization. Its total degree is therefore one, impossible for a map missing a point.

The images of the finitely many graph segments after normalization have zero area. Hence the radial images of the triangles on $`P`$ alone must cover $`S`$, since their union is closed. We may now require all sides at most one, because $`P`$ is fixed and finite and the error tends to zero. In particular $`P`$ is nonempty.

For unit vertices with mutual distances at most one and nonnegative coefficients of sum one we have

```math
 \left\|\sum_{j=1}^3 a_j z_j\right\|^2
 \ge\frac{1+\sum_j a_j^2}{2}\ge\frac23 .
```

The convex hull of $`P`$ must consequently contain the closed ball about zero of radius $`\sqrt{2/3}`$. Indeed its support in each direction is at least that large.

## 6. The area contradiction

Triangulate the boundary of the hull using no new vertices. By Euler's formula there are at most $`2\cdot12-4=20`$ triangles. A triangle in a plane at distance $`h\ge\sqrt{2/3}`$ from zero has vertices on a circle of squared radius $`R^2=1-h^2\le1/3`$. Its planar area is at most $`3\sqrt3 R^2/4`$, attained by the equilateral triangle, for instance by the sine formula for its sides and concavity of log sine on the angles.

At distance $`s`$ from the centre of that circle the area multiplier under radial projection is

```math
 \frac{h}{(h^2+s^2)^{3/2}}
 \le \frac{1}{h^2}\frac{h^2}{h^2+s^2}
 \le \frac{1-s^2}{h^2},
```

where the last step uses $`h^2+s^2\le1`$. The average of $`s^2`$ on the triangle is at least $`R^2/4`$. Indeed if its vertices relative to the circle centre are $`v_1,v_2,v_3`$, integrating barycentric coordinates gives the average $`(3R^2+\|\sum_j v_j\|^2)/12`$. The area of its radial image is therefore at most

```math
 \frac{3\sqrt3}{4}\,
 \frac{R^2(1-R^2/4)}{1-R^2}
 \le \frac{11\sqrt3}{32}<\frac35 ,
```

using monotonicity up to $`R^2=1/3`$. The total would be less than $`12<4\pi`$, although the projected boundary covers the whole sphere. This rules out the octahedral configuration. The six-support theorem now gives the asserted seven supports in every closed unit cube.

## 7. Sources and author checks

The [source record](sources.md) gives the background and the transfer to Borel coverings. [Pokutta, Section 2](https://lemmata.iol.berlin/three-space-color-bounds), obtains four closures and a circle contact statement. [Pelleriti, Sections 2–4](https://lemmata.iol.berlin/three-space-nine), supplies the spatial trace and topological methods. The [six-support reduction](closures.md) gives both the secant signs and actual connected sets with straddling exclusions. The latter matter in counting the exceptional points. The signs alone would leave two antipodal possibilities per edge.

I checked that Section 2 uses open patches of a sphere and requires no trace identity restricted to a single exceptional circle. In Section 3 the five-label hypothesis is confined to the patch. In Section 4 the type A filling need only avoid the opposite side and the outside triple. The diameter argument uses the original spatial fractions off summably small repairs. In Section 5 the representative of a pair is chosen in their intersection up to a vanishing error. Without the subdivision the asserted length bound on all sides would not follow. The last area calculation applies to hull faces, whose edges need not be unit chords.

Run `python3 -I -O -B check_closures.py` in this directory for supplementary [finite checks](check_closures.py). These include all 256 sign strings on the eight triangles, the six ordered possibilities, all 51 nonempty families of triangles on five available labels with every used edge repeated, and the final numerical inequality. The proof is independent of the script.

On 12 December 2026 I repeated the bounded earlier-result search for three-space, unit distances, colour closures, essential supports, ten colours, sphere intersections, Pelleriti and Pokutta. I checked the permanent branches, issue and PR overlap, coordination, the papers above, DataCite including Zenodo, Hexagon, Palomar, the OpenAI index, Omega's problem tree, Principia, Marshall and related code searches. Some venue searches in the source record are limited to indexing, and the fresh Semantic Scholar and OpenAlex citing lists were rate-limited. Two broad three-space claims by Runbiao Fang have restricted files on [Zenodo in July](https://doi.org/10.5281/zenodo.21225479) and [August](https://doi.org/10.5281/zenodo.21927799). The public records give no seven-support result or checkable proof. I found no prior result giving this seven-support conclusion. This is a written proof with author checks, without independent mathematical review, external refereeing or Lean verification.
