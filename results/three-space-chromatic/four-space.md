# Thirteen colours are necessary in Euclidean four-space

**Theorem.** Every colouring of $`\mathbb R^4`$ separating points at distance one uses at least thirteen colours. No measurability assumption is needed. More precisely,

```math
 \chi_{\mathrm m}(S^2(\sqrt3/2))\ge6,\qquad
 \chi_{\mathrm m}(S^3(1))\ge9,\qquad
 \chi(\mathbb R^4)\ge13.
```

Here $`S^j(R)`$ is the sphere of dimension $`j`$ and radius $`R`$, the forbidden distance is chord length one, and the subscript denotes surface measurability. We prove the first inequality for covers up to zero area. This is the new input to the comparison inequalities of [Pokutta, Section 6.4](https://lemmata.iol.berlin/three-space-color-bounds). See [Section 6 below](#6-passing-to-four-space) for the deduction, and the [source and review record](four-sources.md) for scope and attribution. The exact chromatic number remains open.

At radius one we previously used a [pentagon rotation count](sphere.md). The step at the radius here is too long for that estimate. Instead, reflecting the pole in two different planes produces points at exactly the forbidden distance. A repeated pair of colours at antipodal longitudes then becomes impossible. Here antipodality refers to a half-turn on the latitude circle.

## 1. The latitude at a pole

Normalize $`S^2(\sqrt3/2)`$ to the unit sphere. The forbidden inner product and the new chord length are

```math
 b=\tfrac13,\qquad d=\sqrt{2(1-b)}=\tfrac2{\sqrt3}.
```

Suppose five disjoint Borel classes cover almost all the sphere and have no forbidden pairs within a class. A measurable five-colouring gives these by taking Borel cores. We can retain only points of each class in its essential support. At a pole $`p`$ use an orthonormal tangent frame to parametrize its neighbours by

```math
 y(t)=bp+\sqrt{1-b^2}\,u(t),\qquad
 u(t)=e_1\cos t+e_2\sin t.
```

On this circle the forbidden step $`\theta`$ satisfies

```math
 \cos\theta=\frac{b-b^2}{1-b^2}=\tfrac14.
```

The double step is ergodic on longitudes modulo $`2\pi`$, since $`2\cos\theta=1/2`$ cannot be an algebraic integer.

Use the persistent graph of [Pelleriti, Sections 5–6](https://lemmata.iol.berlin/three-space-nine). Two distinct labels form an edge at $`p`$ if on every ball around $`p`$ the product area of ordered pairs of the two classes at separation less than $`h`$ fails to be $`o(h^3)`$ as $`h\downarrow0`$. Edges persist under taking limits of poles. A trace in the chosen frame is a joint weak $`L^2`$ limit of the indicators on covered circles with frames tending to this frame and heights tending to $`b`$. Covered means covered up to zero length. Take traces avoiding the two endpoints of each persistent edge, traces avoiding each individual label present in every neighbourhood in positive area, and traces from the two sides with fixed frame. Let $`P(t)`$ be the union of the positive labels of these finitely many traces.

The following are the angular trace rules we need.

1. Almost everywhere $`P(t)`$ has one or two labels, is disjoint from $`P(t+\theta)`$, and is contained in no persistent edge.
2. For almost every $`t`$, almost every neighbour of $`y(t)`$ on its own neighbour circle has a colour outside $`P(t)`$.

Here are details of how Pelleriti's trace arguments apply at the changed height.

* For the averaging operator $`T_b`$ on the latitude the degree-$`l`$ multiplier is $`P_l(b)`$, the Legendre polynomial. The [integral formula](consequences.md) bounds its modulus by $`O_b(l^{-1/2})`$ for $`l\ge1`$, by comparison with a Gaussian at each end of the integral. For a random chord of length $`h`$, the bound $`|1-P_l(1-h^2/2)|\le lh`$ follows by telescoping the power in that formula. Hence the mean squared change of $`T_b f`$ along this chord is $`O_b(h\|f\|_2^2)`$, by orthogonality. For a spherical polynomial it is $`O_f(h^2)`$. Approximation thus gives $`o(h)`$ for each fixed input. Integrating over independent pairs closer than $`h`$ gives $`o(h^3)`$.
* Apply this to the indicator of endpoint class $`j`$ of an edge $`ij`$. Its average vanishes on $`j`$. If bounded below by a positive number almost everywhere on the other endpoint class in some ball, the edge would fail persistence there. Thus there are covered circles about poles of colour $`i`$ tending to $`p`$ with $`j`$-mass tending to zero and $`i`$-mass zero. Almost every pole has a covered circle by rotation invariance. Compactness gives the avoiding trace. The single-label version follows by choosing poles of that label. Fubini in heights gives the fixed-frame traces.
* For the chord rule, the derivative in the target longitude of the limiting inner-product equation has magnitude $`(1-b^2)\sin\theta>0`$ at each of the two roots. On nearby circles the branches carrying one endpoint to the other are smooth local diffeomorphisms with uniformly bounded Jacobians and inverses. For each branch hold the second circle fixed while passing to a weak limit on the first, using the first longitude as variable. The indicator on the second circle pulled back along the varying branches converges strongly, by approximating the fixed indicator by continuous functions. The product vanishes before the limit, hence also afterwards. Change variables to the second longitude and repeat with the first trace held fixed. This proves disjointness for every pair of traces.
* To see the neighbour exclusion use the usual two-step walk. Parametrize the second step at the varying first endpoint by a smoothly chosen tangent frame on a longitude patch. At the limiting first endpoint the second endpoint map from the two angles has rank two almost everywhere. Indeed the height at $`p`$ of that endpoint is $`b^2+(1-b^2)\cos s`$ in a frame pointing toward $`p`$, and the other longitude changes by rotation as $`t`$ varies. On compact regular subcharts the indicator of the second endpoint therefore converges strongly by the same change-of-variables argument. Pair with the weak first indicator and exhaust the regular charts. The endpoint law is absolutely continuous, so for almost every first longitude its neighbour circle is covered up to zero length. If three labels were active, two colours would suffice there, contradicting ergodicity of the double step.

A persistent triangle is impossible, since one could always select one of the two remaining labels and obtain the same two-colour contradiction. A cyclic graph must therefore contain a square or be a pentagon. For a square, relabel its diagonals $`D,E`$ and call the remaining colour $`X`$. The palette is one of those two diagonal pairs or contains $`X`$. All three states have positive measure by the two-colour obstruction. Moreover $`X`$ is absent in area on some neighbourhood of $`p`$. Otherwise the trace avoiding $`X`$ would make every palette containing it have a second label. Group such palettes with the diagonal containing that label. Within either group any two palettes intersect, again impossible.

## 2. A reflection identity

Write $`F(s,t)`$ for the other common neighbour of $`y(s),y(t)`$ besides $`p`$. If the longitudes are distinct and not opposite, it is the reflection of $`p`$ through the span of the two neighbours,

```math
 F(s,t)=\frac{2b}{1+y(s)\cdot y(t)}(y(s)+y(t))-p .
```

This is a local diffeomorphism of the two angular variables to the sphere. Indeed a point $`z=p\cos\alpha+u(\phi)\sin\alpha`$ in the image has as its two incident longitudes

```math
 \phi\pm\beta,\qquad
 \cos\beta=\frac{b}{\sqrt{1-b^2}}\tan(\alpha/2),
 \qquad 0<\alpha<2\arccos b.
```

The derivative of $`\beta`$ is nonzero in this range. Rule 2 and Fubini in these two coordinates show that $`F(s,t)`$ has colour outside $`P(s)\cup P(t)`$ for almost all such pairs. Indeed each line with one longitude fixed parametrizes an arc of the corresponding neighbour circle with nonzero speed.

Call a longitude good if it is a density point of its own palette value. This holds almost everywhere. If $`s,t`$ are good and the palettes are disjoint pairs, then $`F(s,t)`$ is an area-density-one point of the remaining colour. This follows by product density and the local diffeomorphism. In particular this assertion is valid at fixed angular separations. Just restricting an almost-everywhere two-variable assertion to a line would not suffice.

Two density-one points of one class cannot be at the forbidden distance. A sufficiently small common rotation would preserve membership in that class at both endpoints with positive probability. For example the push-forward of Haar probability on an identity ball of radius $`h`$ in the rotation group is supported on a cap of radius $`O(h)`$ with density $`O(h^{-2})`$, by local submersion coordinates.

Let $`t=s\pm\theta`$, $`v=y(s)`$, $`w=y(t)`$. Then $`v\cdot w=b`$ and $`y(t+\pi)=2bp-w`$. At $`b=1/3`$ the two reflections are

```math
 F(s,t)=\tfrac12(v+w)-p,\qquad
 F(s,t+\pi)=\tfrac34(v-w)-\tfrac12p .
```

Their inner product is $`1/2-b/2=b`$, since $`v+w`$ and $`p`$ are both perpendicular to $`v-w`$. It follows that

**if $`P(s),P(t)`$ are disjoint pairs at one step, then $`P(t+\pi)\ne P(t)`$**

whenever all three longitudes are good. Otherwise the two reflected points have density one for the same remaining colour. Interchanging the two endpoints gives the same conclusion for $`s`$.

## 3. Excluding the square

If the two diagonal states occur one step apart at good longitudes, the opposite longitude to either cannot carry the same diagonal by Section 2. It also cannot carry the other diagonal. Indeed, near two good opposite longitudes carrying different diagonals there are positive measures of pairs with those same values. Their common neighbours $`F`$ approach $`p`$ by the reflection formula and almost all must use $`X`$. This contradicts the absence of $`X`$ near $`p`$.

Thus for almost every occurrence of the two diagonals one step apart, both opposite longitudes would carry $`X`$, contrary to the chord rule. Almost every step must now alternate between a diagonal and a state containing $`X`$, impossible. This rules out all squares.

## 4. Reaching a pentagon

We adapt the [finite-pole and annulus argument](sphere.md) at the new radius. Only pentagons can now be cyclic. At each such pole every palette is almost everywhere a diagonal pair of its pentagon, since it can be neither a single vertex nor an edge.

First, two distinct pentagon poles $`p,q`$ with identical cyclic labelling cannot be at angular separation less than $`2\arccos b`$. Use the two coordinates of Section 2 about $`q`$ in a small open rectangle around $`p`$. For each nonedge of the pentagon the close-pair mass in this rectangle is $`o(h^3)`$ by nonpersistence at $`p`$, after shrinking. This estimate transfers to the plane by bounded distortion on a precompact chart. Almost every line in either coordinate direction omits a diagonal pair almost everywhere, by Rule 2.

Use the slicing observation of [Section 3 of the unit-radius proof](sphere.md). When the omitted pair on a line is $`\{i-1,i+1\}`$ modulo five, the available labels are $`i,i-2,i+2`$. The line carries either just $`i`$ or only labels from $`\{i-2,i+2\}`$ up to zero length, since the two interactions with $`i`$ are negligible. This observation uses the interaction estimate in the whole rectangle. Its proof by packing small squares at half-density crossings does not involve the forbidden chord. Hence every typical line has its positive-length labels in an edge. Almost every two transverse lines have intersecting sets of positive-length labels by Fubini. Fix a horizontal line whose labels meet those of almost every vertical line. An edge containing its labels and the two neighbouring vertices account for all these vertical profiles. One label is absent in area near $`p`$, a contradiction. There are finitely many labellings, so there are only finitely many cyclic poles.

Next there must be a pentagon pole $`p`$ with one nontrivial compact connected set through it for each edge $`ij`$ of that pentagon, such that

```math
 \min_{x\in K_{ij}}\|x-z\|\lt d\lt\max_{x\in K_{ij}}\|x-z\|
 \quad\Longrightarrow\quad
 z\notin\mathop{\mathrm{supp}} A_i\cup\mathop{\mathrm{supp}} A_j.
```

For clarity, the following gives the scale and topology details for this application of [Pelleriti, Section 8](https://lemmata.iol.berlin/three-space-nine).

* Smooth all five classes by a common Haar rotation in an identity ball of radius $`h`$ in $`SO(3)`$. Normalize the positive parts of the fractions above $`1/40`$ to a simplex map. On any fixed finite collection of small closed patches, violations of the local persistent graphs are covered by exceptional caps of total radii $`o(1)`$. Choose the patches inside neighbourhoods with the negligible estimates for every absent pair. At a violation, two such classes have area at least a constant times $`h^2`$ each in a cap of radius $`O(h)`$ by the density bound on the rotation law. Thus each disjoint cap costs a constant times $`h^4`$ in an interaction of size $`o(h^3)`$. A maximal separated set and enlargement suffice. Merge touching caps using geodesic radii, keeping the total bound and violations in the interiors.
* Use disjoint fixed patches about the finitely many pentagons. At each stage choose a small common inner radius scale $`r`$ decreasing geometrically. Add a finite cover by forest patches outside radius $`r/2`$ about those poles. Take $`h`$ so small that the exceptional radii sum to less than $`r/10`$ and the diameters are below the Lebesgue number of this last cover. Around each pole take an inner circle at radius in $`[r,2r]`$ and an outer one in a fixed band $`[a,2a]`$ inside its fixed patch, both free of exceptional caps. Each cap spoils at most its diameter of possible radii. Fill the exceptional caps outside the inner circles in the full graph on five vertices. Each boundary maps to a forest, hence to a tree component, so this is possible. On the outer circles the map has values in the pole's pentagon.
* Some inner circle must be unfillable in that graph at arbitrarily late stages. Otherwise there are global graph maps agreeing with the original threshold maps except on caps of summable total radii. Their positive-coordinate components have diameter eventually less than any fixed $`a_0`$ with $`d\lt a_0\lt \sqrt2`$. Indeed if components span $`a_0`$ infinitely often, take a subsequential limit of starting points off the changed caps, moving the ends by a vanishing distance if needed. This limit is in the essential support of their common label. A nearby density-one point $`z`$ of that label can be chosen to miss the distance-$`d`$ neighbours of all late caps, since these shells have area $`O_d(s)`$ for radius $`s`$. The components cross distance $`d`$ from $`z`$ outside the changes. The two rotation fractions of that label at the crossing and at $`z`$ sum to at most one. This contradicts the threshold. Now the open components would cover the sphere with multiplicity at most two and diameters below $`\sqrt2`$. This contradicts the spherical covering lemma of [Pelleriti, Section 3](https://lemmata.iol.berlin/three-space-nine). Equivalently, a partition of unity for a finite subcover averages chosen representatives to a vector making an acute angle with the point covered. Its normalization has degree one but takes values in finitely many great circles.
* Fix a pole with unfillable inner circles along a subsequence. The homotopic outer loop is in the pentagon and has nonzero winding there, since a zero-winding loop could be filled there. For each edge collapse the rest of the full graph to a point. The resulting map to a circle has nonzero degree on the boundary. Hence the edge midpoint fibre contains a compact connected crossing of the annulus. As in the [degree argument for spatial annuli](closures.md), if the fibre could be separated into two compact parts missing opposite boundaries, a regular level between them would be homologous to one boundary but miss the chosen value. This is impossible.
* Take simultaneous Hausdorff limits of the five crossings. They contain $`p`$ and reach distance bounded away from zero. Strict straddling of distance $`d`$ persists under approximation. For almost every $`z`$ the straddling point at equality misses the changed caps eventually, so the two endpoint rotation fractions exceed the threshold there. Thus $`z`$ cannot have density one in either endpoint class. Openness of strict straddling gives the stated exclusion from both essential supports.

## 5. The antipodal pair in the pentagon

Index vertices cyclically modulo five. Choose a limiting unit secant of each connected crossing limit at $`p`$, giving five unit tangent vectors $`w_i`$ for the edges $`\{i,i+1\}`$. Give each edge the sign of $`u(t)\cdot w_i`$ away from the finitely many ties.

A positive sign gives a point $`x\in K_{i,i+1}`$ with $`x\cdot y(t)>b`$ by a short secant. Thus sufficiently near $`y(t)`$ on the side $`p\cdot z\lt b`$, both labels are excluded, by straddling with $`p`$. A negative sign excludes them on the other side. The exclusions hold on open one-sided neighbourhoods and hence pass to the fixed-frame traces almost everywhere. This uses a countable cover of the regular longitudes.

Consequently at almost every longitude some vertex has both incident signs positive and some vertex has both negative. The minority sign appears twice and its two edges meet at a unique vertex $`m(t)`$. One side of the latitude can use only this vertex. Both sides have positive mass and their labels lie in the same diagonal pair $`P(t)`$. Writing $`D_j=\{j-1,j+1\}`$, we have

```math
 P(t)=D_{m(t)+\varepsilon(t)},\qquad \varepsilon(t)\in\{-1,1\}.
```

All edge signs reverse at $`t+\pi`$, so $`m(t+\pi)=m(t)`$. Section 2 with $`s=t-\theta`$ now shows that the two choices of diagonal are **different** at these opposite longitudes. Hence $`\varepsilon(t+\pi)=-\varepsilon(t)`$ almost everywhere.

Two disjoint diagonals have indices differing by $`\pm1`$ modulo five. Put $`\Delta f=f(t+\theta)-f(t)`$. Applying the chord rule at $`t`$ and $`t+\pi`$ gives

```math
 \Delta m+\Delta\varepsilon\equiv\pm1\pmod5,\qquad
 \Delta m-\Delta\varepsilon\equiv\pm1\pmod5 .
```

Thus $`2\Delta\varepsilon`$ has residue $`0,2`$ or $`-2`$. A change of sign would give $`\pm4`$, impossible. So the sign is invariant under the irrational step, making it constant almost everywhere. This contradicts its antipodal reversal. This proves the first inequality.

## 6. Passing to four-space

We invoke the two analytic palette reductions in [Pokutta, Section 6.4](https://lemmata.iol.berlin/three-space-color-bounds). The first compares the ordinary chromatic number of Euclidean space of dimension at least three with the measurable number on its unit sphere. The second compares a sphere of dimension $`m\ge3`$ and radius $`R>1/\sqrt2`$ with its unit-neighbour sphere, of radius $`\sqrt{1-1/(4R^2)}`$. The instances needed are

```math
 \chi(\mathbb R^4)\ge4+\chi_{\mathrm m}(S^3(1)),\qquad
 \chi_{\mathrm m}(S^3(1))\ge3+\chi_{\mathrm m}(S^2(\sqrt3/2)).
```

The ordinary-to-measurable step uses [Davies, Theorem 1.1](https://arxiv.org/abs/2610.12301) with the single squared distance one, rational as required. The spherical comparison uses $`m=3,R=1`$, and the final two-dimensional neighbour latitude has the nondegenerate height $`1/3`$ computed in Section 1. The analytic inequalities are used in their written form. The formal deduction in Pokutta takes them as hypotheses. Substitution gives $`3+6=9`$ and $`4+9=13`$, as claimed.
