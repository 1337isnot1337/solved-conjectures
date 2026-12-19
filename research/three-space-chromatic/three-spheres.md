# Ten measurable colours on three-spheres of varying radius

Let $`S^m(R)`$ be the round sphere of dimension $`m`$ and radius $`R`$, with chord length one forbidden. Define

```math
 R'=\sqrt{1-\frac1{4R^2}},\qquad
 b=1-\frac1{2R^2},\qquad
 \lambda=\frac{b}{1+b}.
```

**Theorem.** Let $`R>1/\sqrt2`$. Then nine unit-distance-independent Borel sets cannot cover almost all of $`S^3(R)`$. In particular $`\chi_{\mathrm m}(S^3(R))\ge10`$.

Indeed $`R'>1/\sqrt2`$ and $`1-1/(2(R')^2)=\lambda`$. The [two-sphere theorem for the first range of angles](radii.md) and its [extension to all angles in this range of radii](rotations.md) show that five independent Borel sets cannot cover almost all of $`S^2(R')`$. We use only this five-set obstruction at the neighbour radius.

At $`R=1`$ we used a [bound on the areas of fourteen triangles](fourteen.md). As $`R\downarrow1/\sqrt2`$ the permitted sides in the direction sphere approach right angles, and that area estimate no longer suffices. We instead keep track of which side of the separating set is retained. One additional point can be removed from the exceptional set. We then get a two-cycle of odd degree supported on at most eight vertices, with all its edges strictly shorter than a quarter-circle.

## 1. The localization at a fixed chord

Here are the substitutions in [Sections 1–3 of the unit three-sphere proof](fourteen.md). We use those sections as lemmas, giving the parameter checks since both the averaging and the localization depend on the geometry.

Normalize to $`X=S^3(1)`$ with forbidden chord $`d=1/R=\sqrt{2(1-b)}`$. Thus $`0\lt b\lt1`$. Put $`\rho=\sqrt{1-b^2}`$. The neighbours of $`p`$ are

```math
 \Sigma(p)=\{z_p(u)=bp+\rho u:\|u\|=1,\ u\perp p\}.
```

In the original scale the radius is $`R\rho=R'`$. In direction space the step has cosine $`1-d^2/(2\rho^2)=\lambda\in(0,1/2)`$.

Suppose we have nine independent Borel classes $`A_i`$ covering almost all of $`X`$, made disjoint and restricted to their essential supports $`V_i`$ as before.

1. **Area gap and ball fractions.** Compactness of the latitude operator at $`\lambda`$ and the small-rotation argument of [the area gap lemma](consequences.md) give $`\eta>0`$ for five marks on the direction sphere. This uses the five-set hypothesis, since a conflict-free almost-everywhere partition for the random forbidden chord gives independent Borel cores by that argument. Quaternion translations preserve every chord. For the ball fractions at radius $`h`$ and the neighbour averages, formulas (1) and (2) of [the unit proof](fourteen.md) thus hold with distance $`d`$ in (1). Indeed the averaging multiplier $`\sin((\ell+1)\alpha)/((\ell+1)\sin\alpha)`$ at $`\alpha=\arccos b`$ has the same decay. All constants may depend on the fixed radius. The estimates for absent triangles and groups of four give the same exceptional balls for the threshold maps.
2. **Traces.** In the coarea calculation the limiting direction equation becomes $`u\cdot v=\lambda`$. Both partial gradients are nonzero there. Thus the chord disjointness of palettes still holds. The two-step identity $`p\cdot y=b^2+\rho^2 Z`$ with $`Z`$ uniform on $`[-1,1]`$ is unchanged. It gives an absolutely continuous endpoint law and the exclusion of the first palette at the next endpoint. In particular each palette has at most three labels almost everywhere. The identity for approaching from each side is unchanged, as is the trace avoiding any persistent triangle. Persistence means that the integral of the product of the three ball fractions on each neighbourhood fails to be $`o(h^2)`$.
3. **Critical points.** The set of points admitting a nonempty family of persistent triangles using each edge at least twice has volume zero and is totally disconnected by [Section 2](fourteen.md#2-the-critical-set). To check the rescaling there, the squared chord from $`p`$ after two steps is uniform on $`[0,4\rho^2]`$. Its length divided by a small conditioning radius has conditional density $`2s`$ on $`(0,1)`$. The equation on the direction variable at angular displacement $`\gamma`$ in direction $`w`$ is $`u\cdot w=(b/\rho)\tan(\gamma/2)`$. On rescaled compact annuli this again gives the great-circle limit with bounded smooth weights. These are the geometric inputs to the Baire selection, the limiting plane sections and the projection argument there.
4. **Outer degree.** Mark by sides of the distance-$`d`$ spheres about dense density-one anchors as in [Section 3](fourteen.md#3-from-separated-degrees-to-a-single-point). The exceptional-ball shell estimate is $`O_b(s)`$ for balls of radius $`s`$. The dimension-nine parameterization for three simultaneous anchor cuts is still smooth in local frames. Fix numbers $`d\lt d_1\lt d_2\lt\sqrt{2-b}`$. Use long enough lists so the points of $`V_i`$ with a common weak sign word have mutual distance below $`d_1`$, by separation with an anchor near one of two farther points. Choose the separating domain about $`N`$ there with boundary in $`|N\cdot x|\lt b/4`$. A representative $`v`$ of a vertex used on the boundary is within $`d_2`$ of the point $`x`$ for sufficiently late stages by compactness. After projection to $`N^\perp`$ their dot product is at least $`1-d_2^2/2-b/4>b/4`$. Hence the mod-two degree of the projected marked boundary is one.
5. **Localization.** The boundary relations and local vanishing on clopen sets in Section 3 are topological. Distinct points sharing a word cannot lie on its cuts, by the identical tangent-projection argument at a density-one anchor. The function $`z_p(u)\cdot y-b`$ has null zero set when $`p\ne y`$, including $`y=-p`$ because $`b>0`$. For points $`x_j,x_k`$ the identity

```math
 z_{x_j}(u)\cdot x_k-b
 =-\tfrac b2\|x_k-x_j\|^2+\rho\,u\cdot(x_k-x_j)
```

gives the same strict signs off the limiting equators. Thus the four-partner exclusion and the bound of two points per word on a relatively open part of the support apply. The clopen cancellation argument in [Section 5 of the three-space proof](ten.md) gives an isolated point of that support.

Consequently at some $`p`$ there is a nonzero mod-two cycle of label triangles. Take a nonempty subcycle minimal by inclusion. Each triangle $`T`$ in it has a compact set $`D_T`$ containing $`p`$ as a nonisolated point, with the exclusion

```math
 \min_{x\in D_T}\|z-x\|\lt d\lt\max_{x\in D_T}\|z-x\|
 \quad\Longrightarrow\quad z\notin\bigcup_{i\in T}V_i .
 \tag{1}
```

These are exactly the conclusions of the localization in the cited Section 3.

## 2. Removing one more exception

Use the graph of the triangles, with $`m`$ vertices and $`t`$ triangles. Denote the remaining $`9-m`$ labels by $`F`$. At $`z_p(v)`$ make outside and inside lists of graph vertices occurring in positive volume arbitrarily near the point on the corresponding side of $`\Sigma(p)`$. Outside means distance greater than $`d`$ to $`p`$. Call a triangle **mixed** at $`v`$ if it meets both lists. The same vertex may witness both occurrences.

We recall the bounds of [Section 4 of the unit proof](fourteen.md#4-the-cycles-and-their-exceptional-points). For each triangle a limiting unit secant $`w_T`$ of $`D_T`$ excludes its labels on the outside whenever $`u\cdot w_T>0`$, and on the inside for the reverse sign. This follows by (1) with $`p`$ and a nearby point of $`D_T`$. The argument using five marks therefore excludes a four-clique and excludes three common neighbours of an edge exactly as there. Every edge is used at least twice, so every edge is in **exactly two** triangles. Every three-clique is a triangle of the cycle, since its third vertex is one of only two common neighbours of the other two. Every vertex link is two-regular without a three-cycle. Thus every vertex lies on at least four triangles, $`6\le m\le9`$, and $`t\le m(m+6)/9`$ as in that section. Also $`t`$ is even by edge counting, so $`t\le14`$.

A mixed triangle has $`D_T\subset\Sigma(z_p(v))`$ by (1) applied from both sides. This holds at at most two directions per triangle. Indeed three distinct vectors $`bp+\rho v`$ of this form are independent, since $`b>0`$ and three different sphere points are affinely independent. The resulting three equations leave at most two points on $`X`$.

**Octahedron.** For $`m=6`$ use the same exception set $`P`$ as in the unit proof, the directions with an edge between the lists. There are eight triangles and each such direction has at least two mixed triangles. Thus $`|P|\le8`$. The sign patterns and spanning argument there exclude any label on both lists. Off $`P`$ either one list is empty (type A) or the lists are the two vertices of an opposite pair, one on each side (type B).

For the nonpersistence of the triple $`F`$ on $`\Sigma(p)`$, the circle in $`\Sigma(q)\cap\Sigma(p)`$, where $`q=z_p(v)`$, is now given by $`u\cdot v=\lambda`$. Its radius in the normalized scale is $`\rho\sqrt{1-\lambda^2}`$, so the step cosine is

```math
 1-\frac{d^2}{2\rho^2(1-\lambda^2)}
 =\frac{\lambda}{1+\lambda}>0.
```

No secant equator contains this circle because $`\lambda>0`$. The count of at most four changes of ordered pair on the circle is unchanged. If $`F`$ persisted at $`q`$ a trace avoiding it would therefore give an arc of length at least $`\pi/2`$ in angular units with a single forced label on the outside, apart from finitely many zeros. The forbidden step is strictly less than $`\pi/2`$. Two regular points in the interior a step apart can be moved to the outside on a nearby parallel circle, adjusting their separation continuously to keep the chord. This contradicts chord disjointness in the two open patches, as in [the octahedral argument](fourteen.md#six-vertices).

**Larger cycles.** Suppose $`7\le m\le9`$. Start with the directions with at least three mixed triangles as exceptions. There are at most $`\lfloor2t/3\rfloor\le9`$. Elsewhere the lists are disjoint, and one is empty (type A) or the lists together omit at least three vertices (type B), by [the two-list bound](ten.md). In B the patch has at most six physical labels, each graph label fixed to one side. These properties hold in buffered patches by finiteness of the list of labels and the definition using arbitrarily close positive volume.

If we have nine exceptions, then $`m=9`$, $`t=14`$ and $`F`$ is empty. Some exception has precisely three mixed triangles, since $`28\lt9\cdot4`$. Its lists $`A,B`$ are disjoint, since a common vertex would give at least four mixed triangles. Both are nonempty. We may remove it if at least three vertices are omitted, as it gives type B. Otherwise we use the following fact.

**One of the lists is a singleton.** Call edges from $`A`$ to $`B`$ crossing edges. Each lies in two mixed triangles, and each mixed triangle has one or two crossing edges. Thus there are two or three crossing edges. If three, each mixed triangle uses two. Each pair occurs at most once since two edges determine a triangle. Therefore every pair occurs and the three edges are pairwise incident. In a bipartite graph this forces a star. Its leaves are pairwise adjacent in the original graph, giving a four-clique.

With two crossing edges one mixed triangle uses both. Interchanging the lists if needed, the three mixed triangles have the form

```math
 abc,\quad abx,\quad acy,
 \qquad a\in A,\quad b,c\in B,
```

with $`x,y`$ omitted. If $`x=y`$ there is a four-clique. Hence these are the two omitted vertices. Consider over $`\mathbb F_2`$ the chain of all triangles contained in $`A\cup\{x,y\}`$. Its boundary on edges touching $`A`$ consists precisely of $`ax,ay`$, by comparison with the mixed triangles. The boundary is itself a cycle, so it also contains $`xy`$. The clique $`axy`$ must be a face. Removing it from this chain leaves a subcycle, necessarily empty by minimality because it misses the mixed triangles. Hence all triangles touching $`A`$ use only $`a`$ from that list, proving the assertion.

Remove the chosen exception. Fix **one** retained side for the entire construction, choosing at that point the side with the singleton list. We call its neighbourhood type C. On the retained side only one physical label is available there. In cases with no type C patch take the outside as the retained side. In all cases the resulting set $`P`$ has size at most eight.

## 3. Carrying a separating surface into a finite complex

We use [Section 5 of the unit proof](fourteen.md#5-the-curved-shell) with the following choices and details.

**Local fillings.** As there, first treat the octahedron, which needs type B fillings on only five labels with the triple $`F`$ absent. Once this is excluded, the larger cases may use type B fillings on at most six labels. For either step the finiteness of critical points on the closed type B subpatches uses the same transversality argument. At a common limit the tangent gradients are $`\rho u_j`$. The second solution in the span of $`q_j,a_j`$ there is $`2b a_j-q_j`$, at chord distance $`2\rho>0`$ from $`q_j`$. Thus the branches close to the limit have the required submersions. The equations excluding coincident centres are null conditions since $`b>0`$ and the centres are distinct and close. The classification into two or three groups and their positive area use just the five-mark gap and trace conditions checked in Section 1.

The annulus test at a critical point in such a patch is unchanged. If inner boundary maps fail to extend in their target, which is simply connected, Hurewicz gives an integral cycle and connected crossings for the triangles with nonzero coefficient. The annuli are geodesic at small scale. The neighbours of the summably small repair balls are eventually missed for almost every test centre, so the limiting crossings satisfy (1). Every used edge occurs at least twice, sufficient for the graph restrictions in Section 2. At most five labels are impossible, and on six labels this would produce exactly the octahedron. The octahedral argument does not use minimality of a mod-two cycle, so it applies to these crossings once established.

**Separating set.** Split the graph labels into inside and outside copies and leave $`F`$ unsplit. Use the threshold $`1/20`$ after smoothing the at most eighteen labels. Write $`r(x)=\|x-p\|-d`$. Take disjoint open balls of radius $`\epsilon_n\downarrow0`$ at the exceptional points $`z_p(P)`$, then the finite buffered patch cover off smaller balls of half this radius, then the thin shell about $`r=0`$. The construction of [the shell proof](seven.md#4-a-separating-set-with-a-cover-of-multiplicity-two-away-from-the-exceptions) uses only the following repairs.

* In type A cone to a graph label on the allowed side, keeping $`F`$ from being a face if it has size three, as in the unit proof.
* In B use the local fillings above, with a fixed side for every graph label present. The noncritical local complexes collapse to graphs. The target on the whole patch is the two-skeleton, with the open triangle $`F`$ deleted in the octahedral case.
* In C no local interaction estimate or critical-point filling is needed. Only one coordinate of the retained side is allowed. This condition holds on the buffered patch for sufficiently small smoothing radii and permits coning to that coordinate if a small exceptional ball is filled using this patch.

For clarity, the larger critical-point core fillings are always made within B patches. For a fixed cover the critical points in their closed subpatches are finite, so only those on $`r=0`$ require such cores after thinning the shell. Choose the core radii small relative to the shell thickness. Outside the cores the exceptional balls for violations in A and B can be taken below the Lebesgue numbers for the remaining cover, including C, since the family is finite at each stage. The annular test allows the cores to be chosen with boundaries free of these balls. Take summable total repair radii, and choose final half-widths $`t_n\downarrow0`$ so that neither boundary meets repairs, with smoothing radii below $`t_n/10`$. This uses that $`r`$ is 1-Lipschitz, just as for the unit chord.

Write $`U,W`$ for the sums of the repaired outside and inside coordinates. In the closed shell $`|r|\le t_n`$ take

```math
 f=r+U-W,\qquad Z=f^{-1}(0).
```

The two boundaries have opposite strict signs. On $`Z`$ the chosen side together with $`F`$ has total weight at least $`(1-t_n)/2`$, whichever side was chosen. Off the open exception balls at most two of these nine coordinates exceed $`1/20`$. If only one side occurs, its mass is at most $`t_n`$ and at most two labels of $`F`$ occur. In B with both sides present at least one of at most three positive coordinates is discarded. In C we have $`F=\varnothing`$ and at most one retained coordinate regardless of which other labels occur.

Thus on the compact part $`Y`$ of $`Z`$ outside the exception balls the largest retained coordinate is at least $`((1-t_n)/2-7/20)/2>1/16`$ for late stages. On an open neighbourhood of $`Y`$ use connected components of strict superlevel sets at $`1/16`$ with multiplicity at most two by compactness. Their chord diameters are at most $`d+o(1)`$ uniformly by the density-one argument in [Section 5 of the unit proof](fourteen.md). The unrepaired fractions of the physical labels obey the common-rotation inequality for $`d`$. The proof works with either choice of retained side.

**The abstract complex.** Write $`u(x)`$ for the normalized projection onto $`p^\perp`$ in the shell. Uniformly $`x=z_p(u(x))+o(1)`$. The directions of any one component have chord distances at most $`d/\rho+o(1)`$, so their mutual dot products are at least $`\lambda-o(1)>0`$. Take a finite subcover on $`Y`$ and subordinate partition of unity. The nerve map on $`Y`$ takes values in a graph. Realize the graph in direction space as follows.

1. Choose a representative direction for each component from its part of $`Y`$, and for each edge from the intersection on $`Y`$. Give priority in either choice to a direction in $`P`$ whose physical point lies within $`2\epsilon_n`$ of some point of the represented part. Use closed collars. Subdivide each edge once, using the intersection representative in the middle.
2. Label every vertex so chosen from $`P`$ by that vertex of $`P`$, identifying repeated choices. Keep separate abstract vertices for the other choices. Use the resulting half-edges, omitting loops collapsed to points and retaining just one copy of repeated edges. Every such edge uses a single component up to vanishing errors, so its endpoint vectors have positive dot product. Any vertex used at $`x`$ has positive dot product with $`u(x)`$, uniformly bounded away from zero for fixed $`R`$ at late stages.
3. Adjoin all of $`P`$ and all edges and triangles on $`P`$ with strictly positive pairwise dot products. Call the resulting finite simplicial complex $`L`$. We have a map into $`|L|`$ on $`Y`$ by the subdivided graph map and vertex identification. On the collar between $`\epsilon_n`$ and $`2\epsilon_n`$ about each $`z_p(v)`$, interpolate in barycentric coordinates to the vertex $`v`$ as the distance decreases. Use that vertex on the whole inner portion of $`Z`$. The active vertices in this interpolation all belong to $`P`$ by the priority rule. Their pairwise dot products are positive, since the half-edge uses one component and the extra vector $`v`$ is within $`o(1)`$ of $`u(x)`$. Thus the interpolation is indeed in $`|L|`$.

This gives a continuous map $`a:Z\to|L|`$. Normalize the affine realization of $`L`$ by the direction vectors to obtain $`g:|L|\to S^2`$. It is defined since the vertices of each simplex have pairwise positive dot products. Then $`g(a(x))\cdot u(x)>0`$ on $`Z`$.

**A cycle of odd degree.** Extend the barycentric coordinates of $`a`$ continuously to the shell by Tietze. For a small $`\epsilon>0`$ subtract $`\epsilon`$ from each and take positive parts, then divide by their sum. This defines a map to $`|L|`$ on an open neighbourhood of $`Z`$. Indeed on $`Z`$ some coordinate is at least the reciprocal of the number of vertices, and for every nonface some coordinate of that nonface vanishes. There are only finitely many nonfaces. After truncation on $`Z`$ every active vertex still has positive dot product with $`u(x)`$. By shrinking the neighbourhood the positive dot product after applying $`g`$ persists.

Approximate $`f`$ smoothly on the shell and choose a regular level close to zero contained in this neighbourhood, maintaining the strict boundary signs. Its fundamental class modulo two is homologous to a boundary sphere by the sublevel set. The direction map has total mod-two degree one on that level. The composition through $`|L|`$ is homotopic to it by normalized straight interpolation. Hence the image in $`H_2(L;\mathbb F_2)`$ of the level class maps under $`g`$ to the nonzero class of $`S^2`$. By simplicial homology there is a mod-two two-cycle of triangles of $`L`$ with this property. Every triangle lies entirely on $`P`$.

## 4. Eight vertices cannot carry the degree

Choose a cycle of odd degree with as few faces as possible. It has no nonempty proper subcycle, since otherwise the subcycle or its complement would have odd degree. Put $`n,e,s`$ for the numbers of vertices, edges and triangles it uses. Its graph is connected by minimality. Each edge occurs at least twice, so $`3s\ge2e`$. The boundary on these triangles has rank $`s-1`$ by minimality and its image is contained in the graph cycle space of dimension $`e-n+1`$. Therefore

```math
 s-1\le e-n+1,\qquad e\ge3n-6.
```

For each used vertex $`v`$ the normalized triangles of the cycle cover $`-v`$, since a map missing a point induces zero on the second homology of the sphere. Each vertex of a triangle covering $`-v`$ has positive dot product with $`-v`$ by the pairwise dot product condition within that triangle. All three vertices are consequently distinct from $`v`$ and are non-neighbours of $`v`$ in the used graph. Its degrees are at most $`n-4`$. This gives

```math
 3n-6\le e\le n(n-4)/2,
```

impossible for $`4\le n\le8`$. A nonzero simplicial two-cycle needs at least four vertices. This proves the theorem.

## 5. Iteration

Since $`R>1/\sqrt2`$ implies $`R'>1/\sqrt2`$, we obtain

```math
 \chi_{\mathrm m}(S^m(R))\ge\binom{m+1}{2}+4
 \qquad (m\ge3,\ R>1/\sqrt2).
```

Indeed the case $`m=3`$ is the theorem. Each higher dimension adds $`m`$ at the indicated change of radius by the spherical comparison of [Pokutta, Section 6.4](https://lemmata.iol.berlin/three-space-color-bounds). We use the analytic argument there, which treats the reductions as hypotheses in the formal iteration. In particular $`r_j^2=(j+1)/(2j)`$ has neighbour radius $`r_{j+1}`$ for every $`j\ge1`$. At $`r_1=1`$ the spatial comparison gives $`\chi(\mathbb R^d)\ge\binom{d+1}{2}+4`$ for $`d\ge4`$. The same expression for $`d=3`$ is [the separate three-space theorem](ten.md). The higher-dimensional Euclidean inequality is only a corollary. [Davies, Table 1 and Theorem 1.4](https://arxiv.org/abs/2610.12301) already gives much stronger bounds in dimensions five through twenty-four and asymptotically.

## 6. Sources and audit

12 December 2026. [Issue 1701](https://github.com/1337isnot1337/solved-conjectures/issues/1701#issuecomment-7647477708). The bound on three-spheres is a lower bound. No matching upper bound for the whole range is asserted. The new ingredients beyond [the unit-radius case](fourteen.md) and [the two-sphere result](rotations.md) are the removal of one exceptional point, the freedom to choose a single retained side, and the obstruction in the abstract complex. The latter uses the existence of a cycle of odd degree, which is stronger than coverage by a collection of triangles. The proof uses ordinary simplicial homology with coefficients in the field of two elements.

**Author checks.**

1. Checked the fixed-radius changes to all three angular laws. In particular the lower bound for dot products is the strictly positive $`\lambda`$ even when the old area estimate fails. Positivity of $`b`$ is needed both for the affine independence argument and for the margin in the outer degree.
2. The singleton argument uses minimality only for the larger cycles. The six-vertex exclusion works first for any family with repeated edges and the straddling property, including an integral annular obstruction. Thus the dependency on local fillings does not loop back.
3. The new patch in Section 2 is used only with nine graph labels, hence no spare label. The side is chosen once. Truncation of the extended barycentric coordinates in Section 3 keeps the map inside the same complex on a neighbourhood of the whole separator. In Section 4 the degree condition is used once at every antipode, with no assumption that the normalized triangles form an embedded surface.
4. Run `python3 -I -O -B check_ten.py` in this directory. The [script](check_ten.py) checks the lower bound of four incident faces and the singleton conclusion in all relevant cases among 435,474 ordered splits. It also checks the elementary integer bounds in Section 4. The argument is independent of computation. Author review only under the [temporary instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent mathematical review, external refereeing or Lean verification of the new arguments.

**Prior results.** The [unit-radius audit](fourteen.md#6-sources-and-author-audit) and [varying-radius search](radii.md#7-sources-scope-and-author-checks) give the main sources and venue checks. I repeated the two-branch, claim, publication-index and repository comparisons, including three-spheres, unit distance, arbitrary radii, the authors and identifiers there and higher-dimensional chromatic numbers. I checked the [spherical comparison](https://lemmata.iol.berlin/three-space-color-bounds), which uses the lower bound of five on the last two-sphere in its iteration, and the [Euclidean table](https://arxiv.org/abs/2610.12301). The search did not locate an earlier checkable proof of this uniform ten-colour lower bound on three-spheres. The same citation and indexing limitations apply. This is a bounded search, with no claim of a higher-dimensional Euclidean record.
