# Removing the exceptional angles on the two-sphere

**Theorem.** For every $`r>1/\sqrt2`$, five unit-distance-independent Borel sets cannot cover almost all of $`S^2(r)`$. For $`1/\sqrt2\lt r\le\sqrt3/2`$,

```math
 \chi_{\mathrm m}(S^2(r))=6 .
```

The upper bound throughout this interval is the [dodecahedral construction](radii.md#6-six-colours-suffice-on-the-smaller-spheres). The [first lower bound](radii.md) treated all but the steps of finite even order. We now treat these too. At the omitted left endpoint the eight octants paired antipodally admit four colours after boundary assignment by the small-rotation rule of the same construction, so an extension by continuity would be inappropriate. The statement here is about surface-measurable colourings, allowing even an uncovered null set for the lower bound.

Normalize to the unit sphere with five disjoint Borel classes covering almost all of it as before. Keep the notation of [Sections 1–2 of the first proof](radii.md), in particular

```math
 b=1-\frac1{2r^2}\in(0,1),\quad
 d=\sqrt{2(1-b)},\quad
 \rho=\sqrt{1-b^2},\quad
 y_p(t)=bp+\rho u(t),\quad
 \cos\theta=\frac b{1+b}.
```

We need only consider finite even order $`N`$ of rotation by $`\theta`$. Then $`N>6`$, since no multiple of $`2\pi/N`$ is strictly between $`\pi/3`$ and $`\pi/2`$ for even $`N\le6`$. Here an alternating two-colouring of a single circle really exists. There are two replacements for the argument excluding it.

* An alternating choice compatible between circles cannot survive accumulation of their centres. This makes the accumulation set of cyclic poles finite.
* An alternating choice cannot be realized by two physical colours in one-sided strips along the circle with at most three exceptions. This prevents any triangle of the required interfaces. A local version also prevents the ordered pairs of a pentagon from changing at an isolated triangle pole.

## 1. Compatibility between circles

Call a family of distinct poles compatible for two signs if each has a measurable sign function $`H_p(t)\in\{-1,1\}`$ almost everywhere on its neighbour circle, alternating under $`t\mapsto t+\theta`$, and the signs are opposite across almost every forbidden chord between any two sufficiently close circles. Here and below the latter means almost every initial longitude along either smooth solution branch for the second longitude. We use families for which this holds for all pairs in a single small frame patch.

**Lemma.** Such a family has no accumulation point in the patch.

Suppose $`q_n\to p`$ are distinct and different from $`p`$. Fix a frame at $`p`$ and transport it to each $`q_n`$ by the short rotation in their span. For nearby centres $`q,r`$ write $`F_{q,r}(t)`$ for the branch near $`t+\theta`$ solving

```math
 y_q(t)\cdot y_r(F_{q,r}(t))=b.
```

These are circle diffeomorphisms depending smoothly on the parameters because at coincidence the partial derivatives in the two longitudes have absolute value $`\rho^2\sin\theta>0`$. Restrict to a sufficiently small patch, discarding finitely many terms. For fixed $`j`$ and $`n\ne j`$,

```math
 H_{q_n}=-H_{q_j}\circ F_{q_n,q_j}.
```

As $`n\to\infty`$ the right side converges strongly in $`L^2`$ by continuous approximation and uniform bounds on the inverse derivatives. Thus the limit $`H`$ is still a sign function alternating under $`\theta`$. For every $`j`$ we have $`H=-H_{q_j}\circ F_{p,q_j}`$. This does not require the limiting pole to have been in the family.

Write $`q_n=p\cos\epsilon_n+v_n\sin\epsilon_n`$, with $`v_n`$ unit tangent tending along a subsequence to $`v`$. Put $`F_n=F_{p,q_n}`$. Differentiation gives, in $`C^1`$ in longitude,

```math
 F_n(t)=t+\theta+\epsilon_n K(t)+o(\epsilon_n),\qquad
 K(t)=\frac b{\rho\sin\theta}\,v\cdot\big(u(t)-u(t+\theta)\big).
```

Indeed the first variation of the rotated point of longitude $`s`$ is $`b v-\rho(v\cdot u(s))p`$. Since both signs alternate, $`H`$ is invariant almost everywhere under

```math
 G_n(t)=F_n^{-1}(F_n(t)+\theta)-\theta
       =t+\epsilon_n V(t)+o(\epsilon_n),\qquad
 V(t)=K(t)-K(t+\theta).
```

For a smooth test function $`\psi`$, change variables in $`\int(H\circ G_n)\psi=\int H\psi`$, subtract and divide by $`\epsilon_n`$. The inverse expansion in $`C^1`$ gives $`\int H(V\psi)'=0`$. Thus $`H`$ is constant almost everywhere on each complementary arc of the zeros of $`V`$, by using test functions divided by $`V`$ there. But $`V`$ is a nonzero first harmonic since $`b>0`$ and the shift is nontrivial. Its two zeros are antipodal. An arc of length $`\pi`$ contains pairs a step apart on positive length, contradicting alternation. This proves the lemma.

## 2. The set of cyclic poles has only finitely many accumulation points

Retain the persistent pair graph $`G_p`$ and traces of [the first proof](radii.md#1-a-cyclic-pole-with-five-or-four-interfaces). For each fixed pole choose a palette $`Q_p(t)`$ from the finite list there, including avoiding traces for every edge and every label in essential support. The following facts do not require any irrationality.

1. The palette is nonempty almost everywhere and escapes each persistent edge. For almost every $`t`$, almost every point at distance $`d`$ from $`y_p(t)`$ avoids that palette.
2. Palettes are disjoint across the step on the same circle, and across almost every forbidden chord between two sufficiently close circles, with the branch interpretation of Section 1. The proof by [two successive weak limits](four-space.md#1-the-latitude-at-a-pole) applies since both longitude derivatives stay bounded away from zero at all solutions. These are assertions for each fixed pair of circles. They need no common choice of null sets over uncountably many poles.
3. At each pole, $`|Q_p(t)|\le2`$ almost everywhere. Otherwise on a positive-measure set three fixed labels occur in the palette. The actual circles of neighbours of the corresponding $`y_p(t)`$ are covered almost everywhere in just the two other labels, by item 1 and the absolutely continuous two-step law. Select infinitely many such distinct centres converging in a small frame patch. Their two real labels give compatible signs by independence and the diffeomorphism property, contrary to Section 1.

There are only finitely many poles with triangles. Indeed for a fixed triangle the palette must include one of the other two labels almost everywhere, by escape from its three edges and the size bound. It cannot include both, by disjointness across a step. The choice supplies compatible signs between all nearby such poles. Compactness and Section 1 give finiteness.

For a fixed square with remaining label $`X`$, the possible states are the two diagonal pairs and the palettes containing $`X`$. If any state is missing up to measure zero, the other two states are compatible signs across all poles with this same missing state, since any two palettes in one state meet. Hence there are only finitely many such poles. There are also only finitely many square poles with $`p\in V_X`$, where $`V_X`$ is the essential support. The trace avoiding $`X`$ forces a second label in each palette with $`X`$. Group these palettes with the diagonal containing that label. Within each of the resulting two groups all palettes intersect, again giving compatible signs. These finiteness statements are for each of finitely many labellings.

If distinct poles with a fixed square accumulate at $`p`$, then $`G_p`$ contains that square by closedness. Unless $`p`$ is one of the finitely many exceptional square poles just described, $`X`$ is absent in area on a fixed neighbourhood of $`p`$, and one diagonal at $`p`$ has positive measure. At all but finitely many of the approaching poles the other diagonal has positive measure too. The two-centre implicit-function argument of [the first proof](radii.md#1-a-cyclic-pole-with-five-or-four-interfaces) excludes this accumulation, using the fixed neighbourhood and the fixed positive measure at the limit. We do not need a uniform lower bound for diagonal measures at the approaching poles.

Pentagon poles are finite. Their palettes consist of diagonal pairs, so the same [slicing argument](sphere.md#pentagons) excludes two sufficiently close pentagons with fixed labels and no extra edges. Any additional edge would give a triangle, already confined to finitely many poles. Thus the compact set of cyclic poles has finite derived set. We allow isolated square poles to accumulate at members of that finite set.

## 3. No triangle of interfaces

For a simple cycle of labels at a point $`p`$, say we have interfaces if for each cycle edge $`ij`$ there is a compact connected set $`K_{ij}`$ through $`p`$ and a second point, with

```math
 \min_{x\in K_{ij}}\|x-z\|\lt d\lt\max_{x\in K_{ij}}\|x-z\|
 \quad\Longrightarrow\quad z\notin V_i\cup V_j.
 \tag{1}
```

We first prove this impossible for a triangle, even without assuming its edges persistent. Use the two lists of cycle labels on the two sides of the neighbour circle, as in [Section 2 of the first proof](radii.md#2-breakpoints-and-the-two-sides). Each edge meets both lists at at most one point, by (1) and intersection of two distinct circles. Since every pair of distinct vertices is an edge and each vertex lies on an edge, off a set $`P`$ of at most three longitudes at least one list is empty. Thus at every $`t\notin P`$ an open angular interval around $`t`$ has a one-sided strip on which only the two remaining labels occur almost everywhere. Here the coordinates are longitude and height $`s=p\cdot x`$, and the strip is a product with an interval $`(b,b+\delta)`$ or $`(b-\delta,b)`$.

**Two strips.** Suppose there are such strips about $`t_0`$ and $`t_0+\theta`$, on either choice of sides. On both, shrink the heights towards $`b`$ and the angular intervals about the two specified longitudes. Then each smaller strip is monochromatic up to area zero, with opposite labels on the two.

To prove this, write the forward step between heights $`s,t`$ as

```math
 T(s,t)=\arccos\frac{b-st}{\sqrt{(1-s^2)(1-t^2)}},\qquad
 \Delta=1-b^2-s^2-t^2+2bst.
```

At $`(b,b)`$ the step is $`\theta`$ and $`\Delta>0`$. Directly,

```math
 T_s=\frac{t-bs}{(1-s^2)\sqrt\Delta},\qquad
 T_{st}=\frac{1-b^2}{\Delta^{3/2}}>0 .
```

Take heights on each side with full coverage by the two labels for almost every longitude of the respective interval. These good heights have full measure there. For any two good heights across the strips the signs encoding the two labels are opposite under translation by $`T(s,t)`$ wherever defined, almost everywhere in the angular overlap. This is independence of actual points.

Fix a good height $`s`$ of the first strip and distinct good heights $`t,t'`$ of the second. Travel forward to $`t`$, back to another good $`s'`$ in the first, forward to $`t'`$, then back to $`s`$. On a fixed smaller angular interval around $`t_0`$ the sign at $`s`$ is unchanged almost everywhere by the displacement

```math
 L(s')=T(s,t)-T(s',t)+T(s',t')-T(s,t').
```

All intermediate points stay in the original strips by taking both height intervals sufficiently short. The net translation is zero at $`s'=s`$, and the derivative in $`s'`$ is nonzero throughout by the mixed derivative formula. Good $`s'`$ are dense. Continuity of translations in local $`L^1`$ therefore gives invariance under all sufficiently small translations on the smaller interval, so the sign is constant there almost everywhere. This holds at every good $`s`$ in the shortened interval. To see that the constants agree, compare all of them with the sign at a fixed good $`t`$ on a common interval about $`t_0+\theta`$ under the forward shifts. The shifts stay arbitrarily close to $`\theta`$ uniformly as the height widths decrease. The same comparison works at every good second height, proving the two-strip assertion.

Consequently on the complement of $`P\cup(P-\theta)`$ the first-strip label is locally constant. It is independent of the choices of strips because any two choices at the first point can be compared to the same second strip. These choices agree locally, since the open strips remain available at nearby longitudes. The resulting sign function $`H`$ alternates under $`\theta`$ almost everywhere, by using the second strip as a first strip at the next point. Its essential discontinuities, meaning points without a neighbourhood of almost-everywhere constancy, belong to the displayed set of size at most six. There is at least one, since otherwise connectedness makes $`H`$ constant almost everywhere. This nonempty set is invariant under rotation by $`\theta`$ by the almost-everywhere alternation. Every orbit has size $`N>6`$, a contradiction.

## 4. Local repairs and extraction of a cycle

We explain the changes to the annular argument of [Section 1 of the first proof](radii.md). Two issues arise. Several cycles can occur in one graph, and cyclic poles can accumulate at finitely many points. Use the same rotation smoothing, threshold $`1/40`$, and disjoint small caps for absent pairs in any prescribed finite collection of buffered patches. The map away from these caps is a **graph** map on forest patches, since three vertices would give a triangle. On a cyclic patch the pair estimates alone need not ensure this. We use a forest cover as well wherever we need the original map to take values in a graph.

**Crossing for a reduced loop.** Suppose annuli about $`p`$ have inner radii tending to zero and outer radii in a fixed small positive band. On each there is a continuous map into the full graph on the labels, equal to the threshold map off changes in caps of summable total radii over the sequence, with smoothing radii tending to zero. Suppose also that the outer loops are in $`G_p`$ and are not null-homotopic in the full graph. Then there are interfaces for some simple cycle of $`G_p`$.

Indeed the nonempty cyclically reduced edge word of each loop contains a simple cycle, by taking a shortest segment between repeated vertices in the cyclic walk. Pass to a subsequence with this cycle fixed. For each edge in it, the midpoint fibre has a connected compact crossing. Otherwise separate that compact fibre into two compact parts missing opposite boundaries, as in [the separation argument](closures.md). A smooth separating level between them misses the fibre. It contains an essential simple closed curve, since the total level is homologous to a boundary of the annulus. Such a curve is freely homotopic to a boundary up to orientation. Its image avoids the chosen midpoint. This is impossible, since in a graph the cyclically reduced representative of a nontrivial free homotopy class is unique up to cyclic shift, and a loop missing the midpoint reduces without the edge. This usual graph fact follows also by lifting the loop to the covering tree and reading the translation along the axis of its deck transformation. Traversal in reverse does not affect which edges occur. The argument works even when every signed edge count is zero. Take simultaneous Hausdorff limits of the crossings. The density-one argument of the first proof gives (1), since almost every test point's distance circle misses all sufficiently late changes.

**Isolated cyclic points.** At an isolated cyclic pole take a fixed closed disk containing no other cyclic point, small enough for the absent-pair estimates at the pole on a buffered disk. Choose an outer band strictly inside it. At a small scale $`a`$ add a finite forest cover outside radius $`a/2`$ in this disk. Take $`h`$ sufficiently small that all violation caps have total radii below $`a/10`$ and diameters below the required Lebesgue numbers. Choose inner and outer circles missing the caps, of radii in $`[a,2a]`$ and the outer band respectively. Fill the intervening caps in trees. The outer loop lies in the pole graph because it is unaltered and respects both the forest patches and the absent-pair tests at the pole.

If there are no interfaces for any simple cycle of that graph, the inner loop must extend to the disk in the full graph on the available labels, for all sufficiently small scales with these choices. Otherwise take a geometrically decreasing sequence of counterexamples with $`h\to0`$ and apply the crossing argument. Here one may fix the disk, outer band and local labels first, then take $`a`$ sufficiently small, then $`h`$ sufficiently small for the finite covers. Additional pair tests or smaller caps with these bounds do not affect the argument. In particular we can make this repair on a patch with three available labels at any isolated triangle pole, by Section 3. On such a patch the only possible cycle is that triangle.

**At accumulation points.** We claim that some cycle of length four or five must have interfaces somewhere. Suppose otherwise. By Section 3 there are then no interfaces for any cycle. Let $`S`$ be the finite set of accumulation points from Section 2. Use disjoint fixed buffered disks about them, with the absent-pair tests at their respective centres and fixed outer bands. For each scale $`a`$ decreasing geometrically to zero proceed as follows.

1. Outside the open disks of radius $`a/2`$ at $`S`$, the remaining cyclic points form a finite set of isolated poles. Choose disjoint small local disks about them containing no other cyclic point and missing $`S`$. For each prepare the preceding construction with sufficiently small inner scale. Make the sum of the maximum inner radii less than $`a/40`$.
2. Use the forest covers for the local annuli and a finite forest cover of the compact remainder outside radius $`a/2`$ at $`S`$ and the half-inner-scale disks at isolated poles. Take $`h`$ sufficiently small for all finite tests simultaneously, with exceptional radii sum below $`a/40`$ and below each required local bound. Fix the isolated-pole inner circles missing all caps. Their loops are fillable by the isolated-point argument. That test only uses its own local disk. Even if this disk meets the radius-$`a/2`$ neighbourhood of $`S`$, it contains no other cyclic point and has its own annular forest cover.
3. Choose inner circles at $`S`$ at radii in $`[a,2a]`$ and outer circles in the fixed bands, missing both the isolated repair disks and the small caps. This is possible by the radii sums. Outside these new inner disks fill the isolated repair disks and all remaining caps in the working region, the latter in trees. Boundaries of repair disks miss the small caps, so none is cut by a disk boundary. In particular the annuli at $`S`$ now carry graph maps with unaltered outer loops in the respective centre graphs.

Infinitely many nontrivial inner loops at a fixed member of $`S`$ would give interfaces by the crossing argument, since changes in each annulus have total radii $`O(a)`$. Therefore all the remaining disks are eventually fillable. For $`S=\varnothing`$ just use the finite isolated-point construction. In either case this gives global graph maps agreeing with the threshold maps off changes of summable radii. The component diameter and degree contradiction in [the first proof](radii.md#1-a-cyclic-pole-with-five-or-four-interfaces) applies. This proves the claim.

## 5. Completing the square and pentagon arguments

We now have interfaces (1) for a square or a pentagon. Only this particular cycle is used for the lists. The graph at its centre may have extra edges. The exceptional set $`P`$ of [Section 2 of the first proof](radii.md#2-breakpoints-and-the-two-sides) still has at most one point per cycle edge.

**Square.** Use [the band proof](radii.md#3-the-square-cannot-separate-the-sides) with the following change. In a type B neighbourhood the available physical labels are at most three, as before. Its persistent graph might be a triangle. On a compact subpatch of type B there are only finitely many such points by Section 2 above. At every other point the local graph is a forest.

For each choice of exception radii use a finite buffered cover off the smaller exception balls. On the closed B subpatches only triangle poles on the neighbour circle require repair disks, since after thinning the band the other finitely many triangle poles are outside it. At a triangle pole on the circle use disjoint buffered disks within B patches. In these disks the renaming by side is fixed for each split physical label. The smoothed split map agrees with the ordinary one after this renaming at sufficiently small smoothing scales. The isolated-point construction in Section 4 is therefore available with just these three labels. It fills the small inner circles in their graph. Choose the inner scales after the band thickness, with sum of maximum inner radii less than both $`2^{-n-2}`$ and $`\tau_n/40`$ in the notation there. Use forest subcovers of the remaining closed B parts outside the half-inner-scale disks and take the smoothing scale small enough for all these tests. The remaining small caps can be filled as before in a tree in B or by coning to $`X`$ in A. Take their total radii below the same bounds and take final band boundaries missing both kinds of repairs.

Every B repair still uses at most two positive coordinates at a time, with each cycle label restricted to one side. Thus the retained cover has multiplicity one off the exceptions, and the contradiction using at most four gaps on the direction circle is unchanged.

**Pentagon.** On each open arc off $`P`$ at least one list is a singleton and the other has at most two labels. Away from the finitely many triangle poles of Section 2, [Section 4 of the first proof](radii.md#4-a-pentagon-forces-constant-ordered-pairs-on-arcs) gives the locally constant ordered pair and the strip estimate. The proof there uses absence of triangles only at the point in question for uniqueness of the edge across the lists. We show that these pairs agree across every intervening triangle pole.

Suppose the ordered pair changes at such a pole $`y`$ in the interior of an arc. Near $`y`$ one side has just label $`A`$ almost everywhere and the other side has labels $`B,C`$. This follows from the lists at $`y`$ itself, since it is off $`P`$. If the other side had only a single label, no change would be possible. Reverse orientation if needed so that on one adjacent subarc the pair uses $`B`$ and on the other $`C`$. In particular the strip estimate on compact intervals in those subarcs bounds the area in the **wrong** second label by $`o(h)`$ within distance $`O(h)`$ of the neighbour circle. Choose a small disk about $`y`$ with only these three labels and no other cyclic point.

At arbitrarily small fixed scales $`a`$, use geodesic circles $`\partial B(y,s)`$, $`a\le s\le2a`$. Each meets the neighbour circle transversely in two points $`z_1(s),z_2(s)`$, one in each of the specified subarcs. This follows from smoothness and nonzero speed of the curve in normal coordinates at $`y`$. Choose the orientation so that $`z_1`$ has second label $`B`$. Work at fixed $`a`$ first. For each fixed large $`L`$,

```math
 \int_a^{2a}|A_C\cap B(z_1(s),Lh)|\,ds=o(h^2),
 \qquad
 \int_a^{2a}|A_B\cap B(z_2(s),Lh)|\,ds=o(h^2),
```

where the vertical bars denote area and $`A_C,A_B`$ are the physical classes. Indeed the contributing points lie in the strips of area $`o(h)`$ in the wrong label, on slightly enlarged compact intervals. A given point contributes for a range of radii of length at most $`2Lh`$ by the triangle inequality.

Choose $`L`$ large enough that the following two short crossing arcs are available for all small $`h`$, uniformly in $`s`$ in this band. About each $`z_i(s)`$ take an arc of $`\partial B(y,s)`$ extending on each side until the smoothing cap is wholly on that side. It can extend slightly farther so that both endpoints have this property strictly. All smoothing caps along that arc lie inside $`B(z_i(s),Lh)`$ by uniform transversality. On the remaining two arcs the smoothing caps are wholly on the respective sides.

For all but a set of radii of length $`o(1)`$ in this fixed band, both wrong-label areas are below any prescribed positive constant times $`h^2`$. By the upper density bound for the smoothing law we can keep the wrong coordinate below $`1/40`$ throughout each corresponding crossing arc. Choose such an inner circle also missing the exceptional caps of the isolated-point construction, which exclude less than $`a/5`$ of radii. Its threshold map goes from $`A`$ to $`B`$ in the edge $`AB`$, from $`B`$ to $`C`$ in $`BC`$, and back to $`A`$ in $`CA`$, up to orientation, with the remaining arc constant at $`A`$. The endpoints of each crossing arc are pure vertices of the threshold map because the smoothing caps are on the respective sides and the wrong label is below threshold. Thus the circle has winding number of absolute value one in the triangle graph. This contradicts the local filling of Section 4, available for all sufficiently small $`a`$. No pair changes at an intervening triangle pole.

We conclude that the ordered pair is constant on each arc off $`P`$ up to finitely many points. The strip estimate gives the two traces exactly as before, deleting arbitrarily short intervals about these extra points too before passing to the full circle. Thus each arc carries a constant diagonal pair in the angular palette, adding the two traces to its defining collection. The size bound of Section 2 applies also after this addition. Adjacent steps have disjoint pairs. [The five-arc count](radii.md#5-too-few-arcs) forces $`\theta=2\pi/5`$, impossible for a step of even order. This proves the theorem.

## 6. Scope and author audit

12 December 2026. [Tracking thread](https://github.com/1337isnot1337/solved-conjectures/issues/1701#issuecomment-7647477708). This extends [the first range of angles and its source record](radii.md#7-sources-scope-and-author-checks). It gives a complete exact value for the measurable chromatic number on the stated interval. The ordinary chromatic numbers there and the measurable numbers for larger radii do not follow from this exact-value assertion.

**Sources.** [Malen, Theorem 1.1](https://arxiv.org/abs/1412.2091) gives the lower bound five on the earlier range of angles, leaving the even-order case outside that argument. Section 1 here deliberately permits a true alternating colouring on one circle. Our use of [Pelleriti's trace and interface methods](https://lemmata.iol.berlin/three-space-nine) is through the parts of [the latitude proof](four-space.md#1-the-latitude-at-a-pole) and [the first varying-radius proof](radii.md) identified above. The new steps here are the comparison of alternating choices as the pole moves, the mixed derivative test, the annular repairs at the possible accumulation points, and the detection of a change of ordered pair by winding. The upper bound is the classical one.

**Author checks.**

* Section 1 holds a comparison circle fixed to obtain a strong limit. Alternating signs alone would allow rapid oscillation. The conjugation uses the same positive branch at both longitudes. The derivative field vanishes identically at $`b=0`$, which is excluded.
* The two-palette bound is proved using actual two-labelled circles produced by the second-step exclusion. Only after this do we apply it to the persistent graphs. The proof permits the limiting square to have a different set of palette states. Finiteness of the derived set suffices.
* In Section 3 the identity $`\Delta+(t-bs)^2=(1-b^2)(1-s^2)`$ gives the stated mixed derivative. The translation comparison is applied to four fixed good heights before varying one. The exceptional set for local constancy uses the union of the original exceptions and one translate, hence size at most six.
* In Section 4 a nonzero winding argument by itself could miss a commutator. A separating curve in the annulus represents the entire free homotopy class up to inversion. The radius sums for all the small repairs at one stage are controlled **together** before taking the next scale. In Section 5 all openings of the triangular graph occur on patches with only three physical labels. The inner circles showing a change of pair are chosen by an area estimate at fixed inner scale before that scale tends to zero.
* [The finite checks](verify.py) for the preceding result include the exact twelve-face computation. The differential and topological arguments here are written proofs. There is no independent mathematical review, external refereeing or Lean verification of these new steps. Author review is permitted under the [temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

**Earlier-result comparison.** I repeated the two-branch and claim checks and extended [the preceding search](radii.md#7-sources-scope-and-author-checks) to finite even order, rational angles, the orthogonal endpoint and the dodecahedral interval, including Russian searches. I compared Malen and Simmons, the small-sphere results, the Lemmata articles, the restricted-colouring results and the two-sphere construction leads. A repeated search of the publication and repository venues there found no earlier checkable proof for this full interval. The earlier limitations of the citation APIs and web indexes apply. No priority guarantee is intended.
