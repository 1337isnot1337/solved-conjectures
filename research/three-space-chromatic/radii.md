# Six measurable colours on two-spheres of varying radius

For $`r>1/\sqrt2`$ put

```math
 b=1-\frac1{2r^2},\qquad
 \theta=\arccos\frac{b}{1+b}.
```

The angle $`\theta`$ is the step of a unit chord on the circle of unit-distance neighbours of a point of $`S^2(r)`$. Say it has **odd order** if rotation through it has finite odd order.

**Theorem.** If $`\theta/\pi`$ is irrational or the step has odd order, then five unit-distance-independent Borel sets on $`S^2(r)`$ leave positive area uncovered. In particular

```math
 \chi_{\mathrm m}(S^2(r))\ge6.
```

For $`1/\sqrt2\lt r\le\sqrt3/2`$ under the same angle hypothesis there is equality.

This leaves at most countably many radii in the indicated ranges, since the angle is strictly decreasing. In particular it applies at $`r^2=(j+1)/(2j)`$ for every integer $`j\ge1`$. There $`b=1/(j+1)`$ and $`2\cos\theta=2/(j+2)`$ is rational and nonintegral, impossible for a rational multiple of $`\pi`$ by the algebraic integer test. The upper endpoint of the equality interval is $`j=2`$. The restriction on the angle matters to the proof. We make no lower-bound claim here for rotations of finite even order or for arbitrary nonmeasurable colourings of these spheres.

The five-colour lower bound in this range of angles is due to [Malen, Theorem 1.1](https://arxiv.org/abs/1412.2091). We follow [Pelleriti](https://lemmata.iol.berlin/three-space-nine) for angular traces. At radius one and $`\sqrt3/2`$ we used different identities for the special steps in [the unit case](sphere.md) and [the smaller case](four-space.md). Here a separating curve deals with the square at every angle in the theorem. On the pentagon the two sides of the neighbour circle give piecewise constant traces, with at most five breakpoints. This also reveals the rigidity of the case $`\theta=2\pi/5`$.

## 1. A cyclic pole with five or four interfaces

Rescale to $`S^2=S^2(1)`$. The forbidden chord is $`d=1/r=\sqrt{2(1-b)}\lt\sqrt2`$, and $`0\lt b\lt1`$. Suppose five disjoint independent Borel classes $`A_i`$ cover almost all of the sphere, deleting from each its points outside its closed essential support $`V_i`$. Ties can be broken in order. Borel cores of a measurable colouring with respect to completed area would also suffice. At a pole $`p`$ use the neighbour circle

```math
 C_p=\{y:y\cdot p=b\},\qquad
 y_p(t)=bp+\rho u(t),\qquad
 \rho=\sqrt{1-b^2},
```

where $`u(t)`$ is a tangent unit vector of longitude $`t`$. On it the forbidden step has cosine $`(b-b^2)/\rho^2=b/(1+b)`$, so $`\pi/3\lt\theta\lt\pi/2`$. No measurable assignment of two labels almost everywhere on the circle can give different labels at $`t,t+\theta`$ almost everywhere. This follows by ergodicity of the double step in the irrational case and by following an odd cycle in the other case.

Use the graph $`G_p`$ of persistent pairs. An edge $`ij`$ means that in every neighbourhood of $`p`$ the product area of pairs of these colours at separation below $`h`$ fails to be $`o(h^3)`$ as $`h\downarrow0`$. Membership of an edge is closed in the pole. We detail the reduction to interfaces, indicating precisely which arguments from the two special radii carry over.

* A trace consists of joint weak $`L^2`$ limits of all five indicators on almost-everywhere covered circles with frame tending to the given frame and height tending to $`b`$. Include a trace avoiding both labels of each persistent edge, one avoiding each individual label with $`p\in V_i`$, and any other finite collection of traces needed. Let $`Q(t)`$ be the union of their positive labels. By [the latitude argument](four-space.md#1-the-latitude-at-a-pole), almost everywhere it has one or two elements, is disjoint from $`Q(t+\theta)`$ and is contained in no persistent edge. Almost every neighbour of $`y_p(t)`$ avoids $`Q(t)`$ for almost every $`t`$. Indeed the Legendre multiplier estimate there holds for every fixed $`|b|\lt1`$, the chord derivative is $`\rho^2\sin\theta>0`$, and the second-step height $`b^2+\rho^2\cos s`$ has nonzero derivative almost everywhere. The two-label obstruction just proved is the only rotation property used.
* A triangle would require one of the two remaining labels everywhere in $`Q`$ up to a null set, which contradicts that obstruction. For a square, write $`X`$ for the fifth label. Each palette either contains $`X`$ or equals one of the diagonals. All three states have positive measure, since a step must change state. If $`p\in V_X`$, the trace avoiding $`X`$ forces every palette with $`X`$ to have a second label. Group each with the diagonal containing that label. Two palettes in one group always intersect, again impossible. Thus a cyclic graph is a square with isolated vertex or a pentagon. In a pentagon the palettes are diagonal pairs almost everywhere.

* There are only finitely many cyclic poles by [the two-coordinate argument](sphere.md#3-there-are-only-finitely-many-cyclic-poles). In detail, for a point at polar angle $`\alpha`$ with $`0\lt\alpha\lt2\arccos b`$ the two incident longitudes are $`\phi\pm\beta`$ with $`\cos\beta=(b/\rho)\tan(\alpha/2)`$. They give smooth local coordinates since $`\beta'`$ is nonzero. For square poles $`q`$ accumulating at $`p`$ with fixed labels, a fixed positive-measure set of longitudes at $`p`$ has the first diagonal as palette, and a positive-measure set at each $`q`$ has the other. The equations $`y_p(t)\cdot z=y_q(s)\cdot z=b`$ have a local branch near $`p`$ whenever $`|\sin(t-s)|\ge\eta`$ and $`q`$ is close enough. The limiting determinant has magnitude $`\rho^2|\sin(t-s)|`$. Choose $`\eta>0`$ so small that the separation leaves positive measure in the first set for every $`s`$. The solution is different from either pole off finitely many coordinate lines. Both longitude derivatives of the respective equations are then nonzero by the two-root formula. Thus the solution map is locally nonsingular there, so the two neighbour exclusions apply together on a set of positive area near $`p`$. But $`X`$ is absent there. For two nearby pentagons with identical labelling, take the two incident longitudes about one as coordinates near the other. On almost every line a diagonal pair is absent. The remaining labels induce an edge and an isolated vertex, and the [slicing observation](sphere.md#pentagons) for nonpersistent pairs puts the positive-length labels of almost every line in a single edge. It uses only the $`o(h^3)`$ estimates in a precompact rectangle. Almost every transverse pair of lines has intersecting label sets. Fixing one typical line confines almost every line in the other direction to the two endpoints of its edge and their two neighbours. That omits one label in area near the second pentagon, a contradiction.
* Consequently there is a cyclic pole $`p`$ with compact connected sets $`K_e`$ for **all** edges of its cycle, each containing $`p`$ and another point, such that

```math
 \min_{x\in K_e}|x-z|\lt d\lt\max_{x\in K_e}|x-z|
 \quad\Longrightarrow\quad z\notin V_i\cup V_j
 \quad(e=ij).
 \tag{1}
```

Here and below $`|x-z|`$ denotes chord length. We spell out the topological step since both kinds of cycle are now allowed. Use [the annular construction](four-space.md) with disjoint patches at **all** cyclic poles. Smooth by a common Haar rotation of size at most $`h`$ in $`SO(3)`$ and normalize the positive parts of the fractions above $`1/40`$. The law at a point is supported on an $`O(h)`$ cap and bounded by $`O(h^{-2})`$ times area, by local product coordinates for the rotation action. A simultaneous pair at this threshold absent from a chosen patch graph costs $`\gtrsim h^4`$ in an interaction of size $`o(h^3)`$ at scale $`O(h)`$. Use buffered patches on which all estimates for absent pairs hold. For any finite system of these patches the violations are covered by disjoint closed caps of total radii $`o(1)`$, with violations in the interiors, by disjoint packing, enlargement and merging touching caps.

Take inner circles of radii between $`a`$ and $`2a`$ with $`a`$ decreasing geometrically to zero, and outer circles in fixed positive bands in the pole patches. For each stage add a finite forest cover outside radius $`a/2`$. Take $`h`$ sufficiently small for both circles at each pole to miss the exceptional caps and for every exceptional boundary outside the inner circles to lie in a forest patch. We may make all exceptional radii sum to less than $`a/10`$. Fill those exceptional caps in the complete **graph** on the labels using that a loop in a forest lies in a tree. The outer loops lie in the corresponding cycles.

If every inner loop extended into the graph at infinitely many stages, filling also the inner disks would give global graph maps. Their positive-coordinate components have diameters at most $`d+o(1)`$. We give the useful reason. The changes are confined to caps with radii summable over the stages. If connected sets in one positive coordinate span more than $`d+\epsilon`$, move their ends off the caps by $`o(1)`$ using connectedness and pass to a limit at the first end. This limit belongs to the essential support of the label because the original fractions were above the threshold. Choose a density-one point $`z`$ of that label sufficiently near the limit with its distance-$`d`$ circle missing all late repair caps. This is possible since the set of centres meeting a cap of radius $`s`$ this way has area $`O_b(s)`$. The connected set crosses that circle. At the crossing and $`z`$ the original fractions sum to at most one, by using the same rotation, whereas the latter fraction tends to one. This proves the diameter assertion. The same proof works for a subset of a positive coordinate and for split labels whose fractions are bounded by the physical label fraction off the repairs.

An open cover by these components of multiplicity at most two and diameters below $`\sqrt2`$ is impossible. A partition of unity on a finite subcover averages representatives of the sets to a vector with positive dot product with position. Its normalization has degree one but lies in finitely many great circles. Thus at a fixed pole along a subsequence the inner loop is unfillable, and the homotopic outer loop has nonzero winding in its square or pentagon. For each edge collapse the other edges of the full graph to a point. The edge midpoint fibre crosses the annulus in a compact connected set by the [separation and degree argument](closures.md). Indeed separating the fibre into compact parts missing opposite boundaries would give a smooth separating level missing the midpoint but homologous to the boundary. Take simultaneous Hausdorff limits of the crossings. The limits reach a fixed distance from the pole. Strict straddling persists at late stages, and almost every test point has its distance circle disjoint from the late repairs. At an equality crossing of the fibre both endpoint fractions then exceed the threshold, ruling out density one at the test point for either label. Openness of straddling gives (1).

## 2. Breakpoints and the two sides

At $`y=y_p(t)`$ make two lists of cycle vertices. A label is on the plus list if it has positive area arbitrarily near $`y`$ with $`p\cdot x>b`$. Use $`p\cdot x\lt b`$ for the minus list. Membership is closed along the circle. Call a point exceptional if some edge meets both lists, allowing the same vertex on both. Let $`P`$ be the exceptional set.

For an edge meeting both lists we have

```math
 K_e\subset C_y .
 \tag{2}
```

Indeed, if a point of $`K_e`$ were farther than $`d`$ from $`y`$, then points of the plus side sufficiently close to $`y`$ would be strictly straddled, using $`p\in K_e`$. This contradicts (1). The minus side excludes a point closer than $`d`$. Distinct such circles have at most two common points since $`b>0`$, whereas a nontrivial connected set is infinite. Each edge therefore accounts for at most one exceptional point. We have $`|P|\le4`$ in the square and $`|P|\le5`$ in the pentagon.

## 3. The square cannot separate the sides

Assume a square. Off $`P`$ the two lists are disjoint and cross-nonadjacent. If one is empty, only $`X`$ is available on that side locally, up to null sets. Call this case A. Otherwise each list is a singleton and they are opposite vertices of the square. Only these two and $`X`$ can occur locally. The persistent graph there is a forest at the point in question, since a cycle needs at least four labels. Call this case B. These restrictions on available labels hold in a buffered neighbourhood on the respective sides by the definition of a list. In B shrink so that each pair absent from the graph at the centre has negligible interaction on the enlarged neighbourhood.

Split each cycle label according to side, leaving $`X`$ unsplit. Apply the rotation smoothing and threshold $`1/40`$ of Section 1 to the nine labels. The side boundary has area zero. The following constructs continuous simplex coordinates $`a_i`$ on a closed band about $`C_p`$.

* Take disjoint open balls of radius $`\epsilon_n\downarrow0`$ about $`P`$. Cover the portion of $`C_p`$ at distance at least $`\epsilon_n/2`$ from $`P`$ by finitely many patches just described with buffers. Choose $`0\lt\tau_n\lt1/100`$ tending to zero so that the band $`|p\cdot x-b|\le 3\tau_n`$ outside the radius-$`\epsilon_n`$ balls is covered by their interiors. Take $`h=h_n`$ sufficiently small compared with the buffers and $`\tau_n`$.
* In A the threshold map uses cycle labels on at most one side. In B the side is fixed for each of the two available cycle labels, so the renaming preserves the forest condition off the exceptional caps of Section 1. Take the caps for the finite collection of B patches with radii summing to less than $`\min(2^{-n},\tau_n/10)`$, and with diameters below a Lebesgue number so that each meeting the required portion of the band of half-width $`2\tau_n`$ lies in a single patch. Fill such a cap in a tree if using B, or cone to $`X`$ if using A. All B violations are interior to caps. Choose $`t_n\in[\tau_n,2\tau_n]`$ so that neither boundary of the band of half-width $`t_n`$ meets a repair cap, possible since the height is 1-Lipschitz. Use the original map wherever no change was made. The resulting coordinates satisfy A or B outside the open balls about $`P`$, according to the patch used.
* Write $`U,W`$ for the sums of plus and minus coordinates of the cycle. Then

```math
 f(x)=p\cdot x-b+U(x)-W(x)
```

has opposite strict signs at the boundaries of this band. On $`Z=f^{-1}(0)`$ keep only the plus labels and $`X`$. Their sum is at least $`(1-t_n)/2`$. On the compact set $`Y`$ obtained from $`Z`$ by removing the open balls about $`P`$, at most one retained coordinate exceeds $`1/40`$. Indeed if only one side occurs its mass is at most $`t_n`$, and if both occur we are in B with at most two positive coordinates before discarding one. The same at-most-one assertion at threshold $`1/20`$ holds on an open neighbourhood of $`Y`$ by compactness. Use the components of these strict superlevel sets there. They cover $`Y`$ since the five retained coordinates sum to at least $`(1-t_n)/2`$. They have diameters at most $`d+o(1)`$ by Section 1.

Here are details of the resulting obstruction in the direction circle. Pass to a finite subcover of $`Y`$. Each component gives a relatively open and closed part of $`Y`$ because the cover is disjoint. Choose a representative on that part. If it meets a closed $`2\epsilon_n`$-ball about a point of $`P`$, use such a point of $`P`$ instead. Project to the direction circle by

```math
 \pi_p(x)=\frac{x-(p\cdot x)p}{|x-(p\cdot x)p|}.
```

The direction of a representative has dot product at least $`\cos\theta-o(1)>0`$ with that of any represented point. Indeed both heights tend to $`b`$ and the chord distance is at most $`d+o(1)`$. This defines a continuous direction map on $`Y`$. In the collar of radii $`[\epsilon_n,2\epsilon_n]`$ at $`z\in P`$, interpolate its value linearly to $`\pi_p(z)`$ as the radius decreases, normalizing and using the latter value throughout the interior. The collars are disjoint at late stages. Every interpolation uses two directions of points of $`P`$, at angular distance at most $`\theta+o(1)`$ from one another. The map on $`Z`$ still has positive dot product with $`\pi_p`$.

It is onto. Otherwise extend the two coordinates continuously to the band. In a neighbourhood of $`Z`$ the normalized extension still misses some point and has positive dot product with $`\pi_p`$. A sufficiently close smooth approximation of $`f`$ has a small regular level lying there, with the opposite boundary signs maintained. This closed one-manifold is homologous in the band to one boundary by the sublevel set. The normalized extension on it is homotopic to $`\pi_p`$ by straight interpolation, hence has total degree one up to sign. This contradicts missing a point.

It follows that the short arcs of length at most $`\theta+o(1)`$ between the at most four distinguished directions must cover the whole circle, since the remaining image is finite. But some consecutive gap has length at least $`\pi/2`$, and $`\theta\lt\pi/2`$. No such arc can cover any point in the interior of that gap. With fewer than two directions the image is finite anyway. This excludes a square.

## 4. A pentagon forces constant ordered pairs on arcs

Now the cyclic graph is a pentagon. Off $`P`$ both lists are nonempty since all five labels are cycle vertices and each open side is covered almost everywhere. They are disjoint and cross-nonadjacent in the original pentagon. One list is a singleton $`\{A\}`$, and the other is $`\{B\}`$ or $`\{B,C\}`$, where $`B,C`$ in the latter case are adjacent in the original pentagon. Indeed two vertices of a five-cycle have at most one common non-neighbour outside the pair. Locally only these labels are available on the stated sides.

**At the point $`y`$ itself the graph $`G_y`$ has exactly one edge between the two lists.** We justify the assertion even for merely measurable colours. In a connected open region partitioned up to a null set into two parts, negligible interaction $`o(h^3)`$ between them implies one part has zero area. In a precompact smooth chart the distributional gradient of an indicator $`g`$ vanishes, since the gradient of a mollification at scale $`h`$ has local $`L^1`$ norm at most

```math
 C h^{-3}\iint_{|x-z|\lt h}|g(x)-g(z)|\,dx\,dz=o(1),
```

using a slightly larger chart region and bounded distortion. A function with zero distributional gradient is locally constant almost everywhere, proving the assertion by connectedness.

If $`B,C`$ both occur they form an edge of $`G_y`$, by applying this observation on a small open half-disk on their side if the edge were absent. Both must occur in positive area in every such half-disk. Some edge from $`A`$ to the other list must occur, by the same observation on a whole disk, grouping the opposite list together. Both such edges are impossible since $`G_y`$ has no triangle. This proves uniqueness.

The ordered pair of endpoint labels, ordered by side, is locally constant along $`C_p\setminus P`$. Indeed there are finitely many pairs, and the membership of each in the two lists and the persistent graph at $`y`$ is closed. Denote this ordered pair on an open component arc by $`(a_+,a_-)`$. These are the only labels in the limiting traces from the respective sides, almost everywhere on the arc, in the following precise sense.

Near any point of the arc the singleton side has its stated label almost everywhere. If there is a third label $`C`$ on the other side, rename so $`AB`$ is the cross edge. On a suitably small disk about the point the $`AC`$ interaction is $`o(h^3)`$. On a smaller disk the area in $`C`$ in the strip of width $`h`$ along the circle is $`o(h)`$. In fact every such point sees area $`\gtrsim h^2`$ on the $`A`$ side within distance $`O(h)`$. The strip estimate holds on each compact subarc by a finite cover and equivalence of distance to $`C_p`$ and $`|p\cdot x-b|`$ there.

Use longitude and height, for which the area element is $`dt\,d(p\cdot x)`$. The mean length of mislabelled longitudes on each compact subarc, for heights between $`b`$ and $`b\pm h`$, tends to zero. Delete arbitrarily short arcs about $`P`$ to deduce the same for the entire circle. Fubini thus gives sequences of covered heights on each side converging to $`b`$ whose indicators converge strongly in $`L^2`$ to the specified piecewise constant labels. Include these two traces at $`p`$. The palette equals the unordered pair $`\{a_+,a_-\}`$ almost everywhere on each arc by its size bound. It is a diagonal pair. Two arcs joined by a $`\theta`$ step on a positive measure of starting longitudes have disjoint pairs.

## 5. Too few arcs

Every arc has length at most $`\theta`$, since otherwise it is joined to itself. This also excludes the case of no exceptional points. Thus there are exactly five arcs by $`\theta\lt\pi/2`$. Any two consecutive lengths have sum at least $`2\pi-3\theta>\theta`$. Hence a step connects every two consecutive arcs on positive length, and their pairs are disjoint. If some arc is shorter than $`\theta`$, a step also joins its predecessor to its successor on positive length, since the three lengths sum to more than $`\theta`$. Three mutually disjoint pairs cannot fit in five labels.

The only remaining possibility is five equal arcs of length $`\theta=2\pi/5`$. The disjointness graph on the five diagonal pairs is itself a pentagon. A closed walk of length five around this graph must traverse it in order, since a sum of five signed unit steps divisible by five must be $`5`$ or $`-5`$. Thus we may number arcs and vertices modulo five so that arc $`i`$ carries $`\{i,i+2\}`$ in cyclic vertex numbering.

Now look from the **opposite pole** $`-p`$, using the same longitude vectors $`u(t)`$. Here $`b=1/\sqrt5`$, as follows from $`\cos(2\pi/5)=(\sqrt5-1)/4`$. A point $`-bp+\rho u(t+\theta/2)`$ has forbidden dot product with both $`y_p(t)`$ and $`y_p(t+\theta)`$, since

```math
 \frac{b+b^2}{1-b^2}=\frac{b}{1-b}=\frac{1+\sqrt5}{4}=\cos(\theta/2).
```

Every trace at $`-p`$ must avoid both corresponding palettes at almost every such longitude. This is the two-circle weak-limit chord argument of Section 1 with distinct limiting circles. The two branches now have nonzero longitude derivatives in both variables of magnitude $`\rho^2\sin(\theta/2)`$ for the defining equation. With one sampled circle fixed, pull back its indicator along the nearby branch as the other circle tends to its limit. The pullbacks converge strongly by continuous approximation and uniform bounds on the inverse derivatives. Pairing with the weak indicators gives exclusion. Change variable to the other longitude and repeat to pass to both limits. The conclusion holds for the finite list of traces making up the palettes.

Thus on arc $`i`$ shifted by $`\theta/2`$ every such trace has its full mass on $`i+4`$, the only label outside the pairs of arcs $`i,i+1`$. Each trace uses all five labels. But some $`V_j`$ contains $`-p`$, and there is a trace there avoiding $`j`$. This contradiction finishes the lower bound.

## 6. Six colours suffice on the smaller spheres

We give the endpoint detail of the classical dodecahedral colouring recorded by [Malen](https://arxiv.org/abs/1412.2091). Inscribe a regular dodecahedron in the normalized unit sphere, project the faces radially and give opposite faces the same label. The vertices are, before division by $`\sqrt3`$,

```math
 (\pm1,\pm1,\pm1)
 \quad\text{and the cyclic permutations of}\quad
 (0,\pm\varphi^{-1},\pm\varphi),\qquad
 \varphi=(1+\sqrt5)/2.
```

Two distinct vertices of one face have dot product $`\sqrt5/3`$ for an edge or $`1/3`$ for a diagonal, after normalization. For example the face maximizing $`y+\varphi^{-1}z`$ has vertices $`(\pm1,1,1),(0,\varphi^{-1},\varphi),(\pm\varphi^{-1},\varphi,0)`$ in the unscaled coordinates. The dot product lower bound $`1/3`$ holds throughout a projected face. Indeed take convex combinations and normalize. It is strict if either combination is not a single vertex since then its norm is less than one. Opposite faces have dot product at most $`-1/3`$ across them.

Since $`0\lt b\le1/3`$ throughout the claimed interval, this is a Borel six-colouring after deleting the twenty vertices and assigning other boundary points to the first available face in a fixed order. To include the vertices, rotate the argument of this colouring by positive angles tending to zero about a fixed axis through none of the vertices. For each fixed point, sufficiently small such rotations miss every vertex. Face membership is determined by finitely many linear comparisons of the rotated vector, whose signs are eventually constant by analyticity, allowing identically zero comparisons. Take the eventual label at every point. This is Borel by using a sequence of angles, with arbitrary placeholders on deleted points before taking the limit. Every fixed pair retains its distance under the common rotation, so its two eventual labels differ at the forbidden distance. This proves equality.

## 7. Sources, scope and author checks

12 December 2026. [Continuation of issue 1701](https://github.com/1337isnot1337/solved-conjectures/issues/1701#issuecomment-7647090410), with [issue 1688](https://github.com/1337isnot1337/solved-conjectures/issues/1688). Author review under the [temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent review, external refereeing or Lean verification of these arguments.

[Greg Malen](https://arxiv.org/abs/1412.2091), introduction and Theorem 1.1, records the dodecahedral upper bound and proves a measurable lower bound of five in particular for the two angle cases here. His even-numerator condition for a rational multiple of $`\pi`$ in lowest terms means odd order as a rotation. The exact value proved here is six throughout the stated subfamily, including the endpoint where some dodecahedral diagonals have the forbidden length. This differs from the [small-sphere exact results of Cherkashin and Voronov](https://arxiv.org/abs/2611.38307), the [five-colour construction at a smaller radius discussed by Simmons](https://doi.org/10.1017/S1446788700019315), [Ágoston's restricted colourings](https://arxiv.org/abs/2404.14398), and the [simplex-cover problem](https://github.com/1337isnot1337/solved-conjectures/issues/1590). A lower bound for the measurable problem on these spheres does not itself give that bound for all colourings.

The [unit-radius notes](sources.md) and [smaller-radius notes](four-sources.md) record the contributions and dependencies of the two earlier arguments. The general proof uses Pelleriti's methods in Sections 5–8 of [the three-space article](https://lemmata.iol.berlin/three-space-nine) with the chord parameter left variable. The two-centre finiteness argument, separating band and ordered-pair argument on arcs are developed in this package. The exact conclusion uses the old upper construction.

Checks of the generalization:

1. Positivity of $`b`$ is needed for the two-coordinate charts and prevents antipodal centres from having the same neighbour circle. The strict inequality $`d\lt\sqrt2`$ is used in the global cover argument. The projection of a forbidden chord onto the direction circle uses $`\cos\theta>0`$. None of these estimates is claimed uniform as $`r`$ decreases to $`1/\sqrt2`$.
2. In the band the spare label may occur on either side. It is left unsplit. The fillings may change the label fractions inside their caps, so the diameter argument uses the summability of radii before choosing a test point. The four-point count concerns exceptional points on the neighbour circle, independently of the number of components of the separating set.
3. For a pentagon the lists come from ordinary positive-area occurrence. Existence and uniqueness of the crossing edge use negligible interaction on open disks and half-disks. Passage to angular traces requires the separate estimate in strips. This supplies fixed-frame limits without assuming a trace theorem for arbitrary measurable sets.
4. At the equal-arc angle the two longitude branches for opposite poles are transverse. The argument compares traces on the two circles by successive weak limits. It does not infer a statement at a prescribed angle from a null-set assertion on independent angular variables.
5. Run `python3 -I -O -B verify.py` in this directory. The [script](verify.py) checks all ten ordered closed walks, their forced missing labels, the opposite-circle identities and the twelve faces with exact arithmetic in $`\mathbb Z[\varphi]`$. The written proof is independent of these finite checks.

**Earlier-result search.** I compared the two branch catalogues and open and closed threads, including the distinct [multiple-distance question](https://github.com/1337isnot1337/solved-conjectures/issues/1540). I searched on the objects, angle, radii, author names, identifiers, five and six colours, dodecahedral colourings and translations including Russian. The search covered the source papers, Lemmata, arXiv, DataCite including Zenodo, indexed preprint and figure hosts, the OpenAI index, related Erdős records, Leaps in Bounds, Hexagon, Palomar, Omega issues and dev problem tree, Principia, Lee Marshall's releases and results, Formal Conjectures, Open Math Agents, the Justin Sun tracker and personal repositories. Searches of other AI and graph venues including aiXiv, mathdiscoveries, Wikipedia and X depend on indexing. Semantic Scholar returned sparse citation lists and OpenAlex forward queries were rate-limited. I found no earlier checkable resolution of the stated six-colour result. This bounded comparison does not establish priority.
