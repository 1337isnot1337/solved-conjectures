# At least ten colours in three-space

**Theorem.** Let $`A_1,\ldots,A_9`$ be pairwise disjoint Borel subsets of $`\mathbb R^3`$, each avoiding distance one. The complement of their union has positive volume.

Consequently $`\chi(\mathbb R^3)\ge10`$ for arbitrary colourings, by [Koshelev, Kupavskii and Voronov, Theorem 1.1](https://arxiv.org/abs/2610.18907v1). Their measurable transfer uses [OpenAI's character-law rigidity theorem](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/spectral.tex#L64-L70). From a proper Lebesgue-measurable colouring take a Borel subset of full relative measure in each class. The exact chromatic number remains open. See the [source comparison and author audit](ten-sources.md) for scope, previous results and checks. The new arguments have no independent review or Lean verification.

Assume such a covering up to a null set exists. Restrict the classes to their essential supports, still covering up to a null set. Write $`S`$ for the unit sphere and $`\sigma`$ for its area probability measure. We use the following previous steps.

* The [sphere theorem](sphere.md) and [area gap](consequences.md) give a number $`\eta>0`$ such that five measurable marks separating almost every unit chord with both ends in their domain mark at most $`1-\eta`$ of $`S`$. Chords here have the distribution of a uniformly rotated fixed unit chord.
* Use the notation of [Section 1 of the closure argument](closures.md). At $`p`$ the set $`V(p)`$ consists of labels occurring in positive volume in every neighbourhood. Write $`V_i=\{p:i\in V(p)\}`$. Write $`p_i^h(x)`$ for the fraction of the radius-$`h`$ ball at $`x`$ occupied by colour $`i`$. A nonempty label set $`I`$ is a face of the persistent complex $`K_p`$ if on **every** closed ball $`B`$ of positive radius centred at $`p`$ the integral of $`\prod_{i\in I}p_i^h`$ over $`B`$ fails to be $`o(h^2)`$ as $`h\downarrow0`$. This gives a complex on $`V(p)`$ by differentiation of volume. It has no face of size four, by the [overlap estimate](consequences.md). Each of its triangles $`T`$ gives a joint weak trace on $`p+S`$ avoiding $`T`$. This means a weak $`L^2(S,\sigma)`$ limit of the nine indicator functions on almost everywhere covered spheres whose centres tend to $`p`$. The coordinates are nonnegative and sum to one. Each of the six other coordinates has integral at least $`\eta`$, since picking positive coordinates among any five gives a marking as above.
* There is a measurable palette $`P_p(u)`$ including the positive labels of any such limit almost everywhere, with disjoint palettes across almost every unit chord. Also, for almost every independent uniform $`u,v\in S`$, the colour of $`p+u+v`$ is outside $`P_p(u)`$. This is the spatial exclusion of [Pelleriti, Section 2](https://lemmata.iol.berlin/three-space-nine). The union over a countable norm-dense family of traces suffices.

We call a point **critical** if $`K_p`$ contains a nonempty family of triangles with every used edge in at least two of them. The critical set is closed, by closedness of persistence for each face. Near a critical point many more than six labels might occur. In particular we cannot assume local finiteness of the critical set.

The earlier [nine-colour proof](https://lemmata.iol.berlin/three-space-nine) uses finitely many cyclic points in a spherical problem. In three dimensions the analogous finiteness hypothesis is a substantial obstacle. Our proof first shows that the critical set is totally disconnected. We then keep the mod-two degrees of the small exceptional balls as functions on clopen subsets, recording signs with respect to unit spheres about density points. This finds a compact set carrying nonzero degrees. We rule out accumulation on this set using two ways of taking limits on a spherical shell. An isolated degree would force a two-cycle of triangles with genuine geometric exclusions, which we rule out by [the separating shell method](seven.md).

## 1. The critical set contains no nontrivial continuum

At any critical centre $`q`$, for **each** of the nine labels $`i`$ there is a trace whose $`i`$-coordinate has integral at least $`\eta`$. Indeed some triangle of the repeated-edge family omits $`i`$. Otherwise an edge opposite $`i`$ could not be repeated. Use a trace avoiding that triangle. Thus for each $`i`$ we can take a function $`H_{q,i}:S\to[0,1]`$ with

```math
 \int H_{q,i}\,d\sigma \ge\eta,\qquad
 H_{q,i}(u)1_{A_i}(q+u+v)=0
 \quad\text{for almost every }(u,v)\in S\times S .
 \tag{1}
```

We also require $`H_{q,i}(u)=0`$ almost everywhere where $`q+u\notin V_i`$. This holds for traces, since compact subpatches of that open exclusion remain excluded on nearby spheres. The nine functions may come from different traces. In particular the critical set has volume zero. For $`0<r<2`$ condition on $`\|u+v\|<r`$. The marginal of $`u`$ remains uniform, so the probability that $`q+u+v`$ is outside $`A_i`$ is at least $`\eta`$. The conditional distribution of $`(u+v)/r`$ is independent of $`r`$ with a volume density, since the original density at $`x`$ is $`1/(8\pi\|x\|)`$ for $`0<\|x\|<2`$. Thus $`q`$ cannot be a density-one point of any $`A_i`$. Apply differentiation of volume.

Suppose a compact connected set $`C`$ of critical points contains two distinct points. We will find compact connected pieces $`C_n\subset C`$ of diameters $`r_n>0`$ tending to zero and functions $`H_i`$ of integral at least $`\eta`$ such that (1) can be realized for $`q\in C_n`$ with

```math
 \sup_{q\in C_n}\max_i\|H_{q,i}-H_i\|_2\to0 .
 \tag{2}
```

Here are the selection details. Allow as choices all nine-tuples satisfying (1) and the support condition, with values in $`[0,1]`$. In the weak topology of the product of the nine closed unit balls of $`L^2`$, the graph of the choices is compact. Indeed the bounds and integral conditions are weakly closed and the integral of the nonnegative product in (1) is continuous for joint convergence of $`q`$ and weak convergence of the tuple. For the latter, translation is continuous locally in volume and the law of $`u+v`$ has a volume density, giving strong $`L^2`$ convergence of the indicator on the product. The support condition passes to limits by testing on compact subpatches of the open complement as above. The weak balls here are compact metrizable spaces.

Cover the choices by countably many closed norm balls of radius $`2^{-n}`$, using separability. Each is weakly closed, so the sets of points admitting choices in them are closed. By Baire's theorem, starting in $`C`$ and working in successively smaller nonempty relatively open subsets, we can at stage $`n`$ require a fixed such ball, retaining all earlier requirements. The centres of the chosen balls form a norm Cauchy sequence since each finite intersection is nonempty. Their limit supplies the tuple in (2). Each of the relative open subsets contains a nontrivial compact connected piece of arbitrarily small diameter. In fact intersect $`C`$ with a sufficiently small closed ball about one of its points, missing another point of $`C`$. The component of the centre must reach the boundary. Otherwise it has a relatively clopen neighbourhood in the intersection missing the boundary, which would disconnect $`C`$. We use here and below the fact that in a compact metric space a component is the intersection of the clopen sets containing it.

Pick $`p_n\in C_n`$. After passing to subsequences let $`(C_n-p_n)/r_n`$ converge in the Hausdorff metric to a compact connected set $`D`$ of diameter one. In $`B(0,3)`$ take weak $`L^2`$ limits

```math
 1_{A_i}(p_n+r_n x)\rightharpoonup F_i(x).
```

Extend the $`F_i`$ by zero outside this ball. They are nonnegative and sum to one almost everywhere in it.

Fix $`a\in D`$ and take $`a_n\to a`$ with $`q_n=p_n+r_na_n\in C_n`$. If $`L_t H(d)`$ denotes the normalized circle average over $`u\cdot d=t`$ on $`S`$, (1) gives for almost every $`x`$ in the ball

```math
 1_{A_i}(p_n+r_n x)
 \,L_{r_n\|x-a_n\|/2}H_{q_n,i}
 \left(\frac{x-a_n}{\|x-a_n\|}\right)=0 .
```

Indeed condition on $`u+v=r_n(x-a_n)`$. Its density is positive for $`0<r_n\|x-a_n\|<2`$, and the conditional distribution of $`u`$ is uniform on the indicated circle by rotation invariance. The circle average as a function of $`x`$ tends strongly in $`L^2`$ to $`L_0 H_i((x-a)/\|x-a\|)`$. To see this, the operators are uniformly bounded into that space by polar integration about $`a_n`$, since each $`L_t`$ is a contraction by Jensen and rotation invariance. For a fixed continuous input convergence follows by dominated convergence. Apply (2) and continuous approximation.

The limiting product is zero almost everywhere by weak-strong pairing. Multiply by $`1/\|x-a\|`$ and integrate, using polar coordinates about $`a`$ and symmetry of the law of two uniform orthogonal vectors. We obtain

```math
 \int_S H_i(u) D_{i,u}(u\cdot a)\,d\sigma(u)=0,\qquad
 D_{i,u}(t)=\int_{u^\perp}F_i(tu+w)\,dw .
 \tag{3}
```

**The slice at the specified offset.** For almost every $`u`$, $`D_{i,u}`$ has a continuous representative, as in [Section 3 of the projection argument](projections.md). We need it to agree in (3) at the particular offset depending on $`u`$. For a smooth input $`f`$ supported in $`B(0,4)`$ its plane integrals $`D_u f`$ satisfy

```math
 \int_S \|D_u f\|_{H^1(\mathbb R)}^2\,d\sigma(u)
 \le C_0\|f\|_2^2 .
```

The bound on the function follows by Cauchy–Schwarz on slices. The one on its derivative follows by Plancherel and polar coordinates, since its one-dimensional Fourier transform is $`\widehat f(\rho u)`$. Thus smooth approximations in $`L^2`$ give convergence to the continuous representatives in mean square of the uniform norm, by one-dimensional Sobolev embedding. On the other hand the average over $`u`$ of the plane integral of an absolute error through $`a`$ is a constant times its volume integral weighted by $`1/\|x-a\|`$, by the same polar calculation. This weight is locally square integrable. The two limits therefore agree at the required offsets for almost every $`u`$.

Use (3) for a countable dense subset of $`D`$. By continuity and connectedness, for almost every $`u`$ with $`H_i(u)>0`$ the continuous projected density vanishes throughout the interval $`u\cdot D`$. Choose two points $`a,b\in D`$ at distance one. For each $`i`$ there is such a direction with $`|u\cdot(a-b)|>\eta/2`$, since the discarded band has area fraction $`\eta/2`$. The interval contains the projection of the open ball of radius $`\eta/4`$ about $`(a+b)/2`$. Its integral being zero forces $`F_i=0`$ almost everywhere in that ball. Applying this to all nine labels contradicts their sum. This proves the assertion.

## 2. Degrees on small exceptional balls

Work in the closed ball $`B_*`$ of radius twelve about zero. Its critical subset $`C_*`$ is compact and totally disconnected, hence has a base of clopen subsets. This follows from the component fact in Section 1 by compactness. It also gives finite clopen partitions of arbitrarily small mesh.

Use the smoothing map of [Section 4 of the closure argument](closures.md). At radius $`h`$ its coordinates are the normalized positive parts of $`p_i^h-1/20`$, where $`p_i^h`$ is the volume fraction of label $`i`$ in a radius-$`h`$ ball. Recall the following features of that argument.

* At each point $`x`$ one can choose a patch on which the integral of the product of the $`p_i^h`$ for each face absent from $`K_x`$ is $`o(h^2)`$. This is exactly nonpersistence for the finitely many absent faces. Use smaller closed patches in their interiors.
* Given any fixed finite list of these patches, violations of the corresponding complexes on the smaller patches lie in the interiors of pairwise disjoint closed balls of total radii $`o(1)`$. Indeed each violation costs a constant times $`h^3`$ on a ball of radius proportional to $`h`$ by the Lipschitz bound on the fractions. Pack, enlarge and merge touching balls, as in the cited argument.

For each $`n`$ use a finite patch cover of $`B_*`$ and an additional one with noncritical centres covering the compact part at distance at least $`1/n`$ from $`C_*`$, with interiors covering in both cases. Choose $`h=h_n\downarrow0`$ so that total exceptional radii are below $`2^{-n}`$ and diameters are less than a Lebesgue number of the additional cover on that compact part. The finitely many balls at each stage depend only on these patches and scales. Outside the interiors of the exceptional balls the map takes values in the full two-dimensional simplex skeleton $`Y`$ on the nine labels. We use only balls well within $`B_*`$.

For each exceptional ball $`B`$ there, the map of its boundary represents a two-cycle on $`Y`$ with coefficients $`c_{B,T}\in\mathbb F_2`$ on the triples $`T`$. Indeed take the image of the mod-two fundamental class. As $`Y`$ has no three-cells, the cellular two-cycle representing it is unique. Equivalently, the coefficient on $`T`$ is the degree modulo two after collapsing the complement of the open triangle to a point. A nonzero coefficient requires hitting the barycentre.

If the ball is entirely at distance at least $`1/n`$ from $`C_*`$, the coefficients all vanish. Its boundary maps into a single noncritical patch's complex. A nonzero two-cycle there would use every edge of its support at least twice. Thus balls with nonzero cycles are within $`o(1)`$ of $`C_*`$.

### Keeping track of unit spheres

For each label $`i`$ take a countable list $`Z_i`$ of density-one points of that colour dense in $`V_i`$. Require the unit sphere about each of them to avoid all sufficiently late exceptional balls. This is possible since a radius-$`s`$ ball for small $`s`$ has a unit-neighbour shell of volume $`O(s)`$ and the total radii are summable. Almost every point avoids all late shells. We may use an empty list for an empty support.

Also choose the anchors so no point of $`C_*`$ lies on three cutting spheres from distinct labels. Indeed triples of centres having such an incidence form a null set in nine-dimensional space. They lie in the image of $`C_*\times (S\times S\times S)`$ under $`(x,u,v,w)\mapsto(x+u,x+v,x+w)`$. Use the volume-zero conclusion of Section 1 and smooth coordinate charts, which give locally Lipschitz maps between spaces of dimension nine. Thus we can sample the lists independently with volume densities, choosing one anchor in each rational ball with positive volume of the respective colour. The countably many conditions hold simultaneously almost surely.

With any fixed finite initial lists, split each label $`i`$ into labels $`(i,w_i)`$ according to the signs of $`\|x-z\|-1`$ for these $`z\in Z_i`$. For all sufficiently large $`n`$ this gives a continuous map off the interiors of the exceptional balls into the complex of triangles, edges and vertices on the split labels having distinct underlying labels. In fact the positive $`i`$-coordinate misses every cutting sphere of its list. On that sphere

```math
 p_i^{h_n}(x)+p_i^{h_n}(z)\le1
```

by translating the two points by a common uniform vector in the small ball, and the second term tends to one. Thus the split coordinates extend by zero on the cuts. On each exceptional ball one word suffices per label since all these spheres miss the ball. Its boundary cycle just has these words appended. On forgetting any of the signs the coefficients add over the forgotten signs.

Whenever we take a limit point $`x`$ of occurrences of a fixed split label as $`n\to\infty`$, we have $`x\in V_i`$ and the signs hold weakly, meaning that equality is allowed for either sign. Indeed a positive coordinate comes from a ball containing positive volume of the colour. Two fixed points in $`V_i\cap B_*`$ at distance greater than one cannot have the same weak signs for the full list. An anchor sufficiently near the first separates them strictly. By compactness, sufficiently long **finite** initial lists already ensure that two points of $`V_i\cap B_*`$ with the same weak signs have distance less than $`3/2`$.

### A nonzero degree

Choose a bounded smooth open set $`\Omega`$ containing the closed radius-five ball, with closure in the open radius-nine ball, whose boundary misses $`C_*`$ and all sufficiently late exceptional balls. Here and subsequently a smooth open set may have several components. To make the choice, use a fine finite clopen partition of $`C_*`$ to divide the critical points between the two sides. No piece meets both prescribed sets. Assign pieces meeting neither to either side. The two resulting closed sets are a positive distance apart. Use a smooth function equal to zero and one on neighbourhoods of the respective sets and one outside the outer ball. Take the sublevel at a regular value strictly in between. Almost every value avoids all late exceptional balls, since each ball spoils a set of levels of length at most a constant times its diameter by the bounded gradient. This also works for any two disjoint prescribed compact sets, placing all critical points on assigned sides when the assignment is clopen and compatible with the prescriptions.

Take finite lists as above. On $`\partial\Omega`$ realize the split-label map in space by giving each split label a representative in $`V_i\cap B_*`$ with those weak signs and extending affinely over triangles. Where no representative exists, use an arbitrary point. These latter labels do not occur on the boundary for large $`n`$, by compactness. For large $`n`$ every representative used at a point of the boundary is within two of it, by the same compactness argument and the $`3/2`$ bound. The realization is homotopic to the inclusion off any point in the open unit ball, by straight interpolation. Choose a point there outside the finitely many realized triangles. The total mod-two degree about that point is one. It follows that the map into the split complex already has nonzero image of the boundary class, by composing with realization and radial projection from the chosen point.

This class is the sum of the split cycles on the exceptional balls in $`\Omega`$. Indeed remove their interiors and use the boundary relation of the resulting compact three-manifold. In particular $`C=C_*\cap\Omega`$ is nonempty and compact, and after taking a subsequence some fixed split triangle has coefficient one in the sum.

## 3. Localizing the degrees

For any label set $`I`$ write $`\Sigma_I`$ for the product of the two-point sign spaces over the full lists of its labels. It has a countable clopen base of cylinders prescribing finite initial words. Write $`\pi_I`$ for projection keeping just those signs, leaving a spatial variable unchanged when present.

For each triple $`T`$ we define a finitely additive mod-two function $`\mu_T`$ on the clopen subsets of $`C\times\Sigma_T`$. At stage $`n`$, for each exceptional ball in $`\Omega`$ with $`c_{B,T}=1`$, put a unit mass at a closest point of $`C`$ to its centre, marked by the signs at its centre for $`T`$. Use the same closest point and sign choices for all the triples of that ball, resolving ties arbitrarily. Its distance from the ball is $`o(1)`$ uniformly by Section 2. By compactness every clopen is a finite union of basic clopens from a countable base. Pass to a single diagonal subsequence making all the parities on clopens eventually constant. These eventual values are $`\mu_T`$. We use only finite additivity.

By the last paragraph of Section 2 some $`\mu_T`$ is nonzero. For every edge $`E`$ we have the identities on clopens of $`C\times\Sigma_E`$

```math
 \sum_{T\supset E}(\pi_E)_*\mu_T=0 ,
 \tag{4}
```

where pushforward means evaluation on the inverse image. These follow from the cycle condition on each ball.

Care is needed because a clopen of total parity zero may contain two smaller clopens of parity one. The support of $`\mu_T`$ consists of the points every clopen neighbourhood of which contains a clopen of value one. It is closed. Every clopen disjoint from it has value zero by compactness and finite disjoint refinement. Thus evaluations on two clopens agreeing on the support are equal. Write $`M_T`$ for the projection of this support onto $`C`$ and $`M=\bigcup_T M_T`$. These are compact and $`M`$ is nonempty.

For $`s\in\Sigma_T`$ let

```math
 L_T(s)=\{x\in\overline\Omega:x\in V_i\ \text{and all signs of }s
 \text{ hold weakly at }x\text{ for each }i\in T\}.
```

This is a closed relation in $`(x,s)`$. If $`(p,s)`$ belongs to the support of $`\mu_T`$, then $`p\in L_T(s)`$. Indeed one can approximate this pair by marked balls with nonzero coefficient, by using nested clopen neighbourhoods. The boundary of each ball hits the triangle barycentre and the signs are constant on it for each fixed finite prefix eventually.

There are two geometric facts about $`L_T(s)`$.

1. If some distances from $`z`$ to $`L_T(s)`$ are strictly below one and some strictly above, then $`V(z)\cap T=\varnothing`$. Otherwise an anchor of one of those labels could be chosen close to $`z`$, separating two points with the same signs.
2. If $`L_T(s)`$ has at least two points, none of them is on a cutting sphere of a label of $`T`$. Indeed suppose an anchor $`z`$ is at distance one from one point. If its distance from another differs from one, strict straddling occurs on one side near $`z`$, contradicting density one at $`z`$ by fact 1. If both distances are one, the two unit vectors from the points to $`z`$ are distinct. There is an open cone of displacements giving derivatives of strictly opposite signs for the two distances, for instance about the difference of these vectors. Again straddling occupies a positive fraction of arbitrarily small balls at the anchor.

### The local vanishing rule

Let $`U`$ be smooth with $`\overline U\subset\Omega`$, boundary disjoint from $`C`$ and all late exceptional balls. Put $`A=C\cap U`$. Suppose $`\partial U`$ misses $`L_T(s)`$. Then for a sufficiently long prefix cylinder $`W`$ about $`s`$,

```math
 \mu_T(A\times W')=0
 \quad\text{for every clopen }W'\subset W .
 \tag{5}
```

Indeed by compactness already finitely many weak sign conditions and the support conditions have no common solution on the boundary. With these or any longer fixed words extending them, the corresponding split triangle's barycentre is missed there for large $`n`$, by the limit-point property of Section 2. Its degree is zero. The boundary relation in $`U`$ gives the sum of the coefficients in $`U`$, which is the limiting evaluation in (5) for this cylinder. The centres of balls with nonzero coefficients and their assigned points are on the same side of $`\partial U`$ for large $`n`$, since the boundary stays away from $`C`$. Subdividing into cylinders proves (5).

There is an immediate consequence at an **isolated point $`p`$ of $`M`$**. For any $`(p,s)`$ in the support of $`\mu_T`$, $`p`$ is nonisolated in $`L_T(s)`$. Otherwise take $`U`$ so small that it contains no other point of $`M`$ and its boundary misses $`L_T(s)`$. This is possible by first prescribing an inner and outer ball within which to do the smooth separation of Section 2. Equation (5) would give a whole neighbourhood of $`(p,s)`$ on which all evaluations vanish, since over $`A`$ the support projects only to $`p`$. This is impossible.

## 4. Two restrictions on equal signs

Write $`x\sim_i y`$ if both points belong to $`V_i\cap\overline\Omega`$ and have the same weak signs for $`Z_i`$, meaning some common full word is possible. This relation is closed by compactness, and the two geometric facts of Section 3 hold also for a single label. In particular, for distinct related points neither point lies on any of these cutting spheres and the word is unique.

We will use the two subpalettes of $`P_p`$ on the inside and outside of $`p+S`$ given in [Section 1 of the closure argument](closures.md). Both are nonempty almost everywhere. They come from taking weak limits on shrinking shells and integrating on the respective sides. An open one-sided spatial exclusion excludes the label from the corresponding subpalette almost everywhere there.

Suppose $`p\sim_i y`$ with $`p\ne y`$. At $`p+u`$ put

```math
 a(u)=u\cdot\frac{y-p}{\|y-p\|}-\frac{\|y-p\|}{2}.
```

If this is positive, $`p+u`$ is strictly closer than one to $`y`$. The straddling exclusion with $`p`$ then forbids $`i`$ on an open neighbourhood on the outside of $`p+S`$. If it is negative, the exclusion is on the inside. Its zero set has area zero.

**Four labels cannot relate the same distinct pair.** Otherwise at almost every direction one side excludes all four, so a choice from that side gives a marking by five labels, impossible.

**Only finitely many points have partners a fixed distance away for four labels.** More precisely, fix $`\delta>0`$. Call a label long at $`p`$ if $`p\sim_i y`$ for some $`y`$ with $`\|y-p\|\ge\delta`$. The points where a specified label is long form a closed set. The partner may be different for each label. If infinitely many points had four long labels, pass to distinct $`p_j\to p`$ with the same four, with partners $`y_{j,i}\to y_i`$, and $`(p_j-p)/\|p_j-p\|\to d`$. The relations pass to the limit. Use $`a_i(u)`$ as above for $`p,y_i`$.

For almost every $`u`$, none of $`u\cdot d`$ and the four $`a_i(u)`$ vanish. Suppose $`u\cdot d>0`$. For all sufficiently large $`j`$, $`p_j+u`$ is outside $`p+S`$. For each positive $`a_i(u)`$ it is also strictly closer than one to $`y_i`$, so $`i`$ is excluded in a full neighbourhood. Each negative $`a_i(u)`$ stays negative for the pair $`p_j,y_{j,i}`$, excluding $`i`$ on the inside of $`p_j+S`$. Thus the **inside** subpalette there escapes all four. If $`u\cdot d<0`$, interchange inside and outside, getting an **outside** choice escaping all four. For each $`j`$ the strict inequalities describe measurable patches. Ignoring the countable union of the null exceptional sets, their successful domains have area fraction tending to one. Marking by the other five labels contradicts the area gap.

### A region with at most two points per word

There is a nonempty relatively open part of $`M`$ in which for each label at most two points have any one common word, counting only points of its essential support. To prove this, use the closed norm-ball argument of Section 1 on the compact set $`M`$ of critical points. In a nonempty relative open subset we can choose the tuples in (1), with the support condition, all within $`\eta/10`$ in each coordinate of **one** chosen tuple there, by first choosing a norm ball of radius less than $`\eta/20`$. Shrink the subset also to have diameter less than $`\eta/10`$.

Suppose three distinct points in it have a common word for $`i`$. Denote the points by $`x_1,x_2,x_3`$. Exclude the three bands

```math
 \left|u\cdot\frac{x_j-x_k}{\|x_j-x_k\|}\right|\le\eta/10
 \qquad (j\lt k).
```

The discarded fraction is at most $`3\eta/10`$. In any remaining direction take the point $`x_j`$ with middle dot product. From $`x_j+u`$ the other two are strictly on opposite sides of distance one by the diameter bound. Thus $`x_j+u\notin V_i`$. On the remaining domain at least one of the three chosen $`H_{x_j,i}(u)`$ is therefore zero almost everywhere. This is impossible. The integral of the reference coordinate is at least $`\eta`$, and is bounded above by the discarded fraction plus the sum of the three $`L^1`$ errors, at most $`6\eta/10`$ in total.

## 5. The set carrying degrees has an isolated point

Suppose $`M`$ has no isolated point. Choose a clopen $`B`$ of $`C`$ meeting $`M`$ only in the region with at most two points per word, and meeting it nontrivially. Using the smooth separation of Section 2, take $`U`$ as in (5) with $`C\cap U=B`$. Fix $`\delta>0`$ smaller than the distance from $`B`$ to $`\partial U`$.

Since $`M\cap B`$ is infinite, we may choose a point there with at most three long labels for this $`\delta`$. Let $`J`$ consist of those labels. By closedness and finiteness of the labels there is a clopen $`B_0\subset B`$ of $`C`$ meeting $`M`$ nontrivially such that throughout $`B_0`$ all long labels belong to $`J`$.

For any clopen $`A\subset B_0`$ and triple $`T`$, consider the function on the word space alone given by

```math
 \nu_{A,T}(W)=\mu_T(A\times W).
```

Every $`s`$ in its support comes from some $`(x,s)`$ in the support of $`\mu_T`$ over $`A`$, by compactness. This uses inclusion in the projection of the support, which suffices even if cancellation occurs in that projection. For any edge the sums of the projected $`\nu_{A,T}`$ are zero, by (4).

We claim $`\nu_{A,T}=0`$ whenever $`T\not\subset J`$. Suppose otherwise, and take $`s`$ in its support and $`x`$ as just described. Since some label of $`T`$ is not long at $`x`$, $`L_T(s)`$ misses $`\partial U`$. By (5), $`\nu_{B,T}`$ vanishes on a neighbourhood of $`s`$, meaning it vanishes on every clopen inside it. Since $`\nu_{B,T}=\nu_{A,T}+\nu_{B\setminus A,T}`$, the word $`s`$ must be in the support of $`\nu_{B\setminus A,T}`$. There is consequently a point $`y\in M\cap(B\setminus A)`$ with $`y\in L_T(s)`$.

For every label of $`T`$ its word in $`s`$ is shared by $`x,y`$, which are distinct. No third point of $`M\cap B`$ in the label's essential support can have this word. Also $`x`$ is on none of these cutting spheres. Thus even one of the three words identifies $`x`$ uniquely among the possible points in $`M\cap A`$, and $`x`$ then determines all three words.

In particular projection to the two words for any edge $`E`$ of $`T`$ is injective **on the whole support** of $`\nu_{A,T}`$, since the reasoning applies to every word there. The projection is a homeomorphism on that compact support, and the projected function has the projected support. To see the latter statement, a clopen subset of the support has clopen image relative to the projected support. This image is cut out by an ambient clopen, by separating two disjoint compact sets in a space with a clopen base. Evaluations are unchanged by modifications off the support. Thus any nonzero evaluation localized near a support point can also be detected in projection.

Choose an edge $`E`$ containing a label outside $`J`$. By the projected cycle equation there must be some **other** triple $`T'`$ containing $`E`$ whose projected support contains the two words from $`s`$. Otherwise all other terms vanish in a neighbourhood and so does the term for $`T`$. Lift to a word in the support of $`\nu_{A,T'}`$. Since $`T'\not\subset J`$, the same construction supplies two points, one in $`M\cap A`$ and one in $`M\cap(B\setminus A)`$. The shared edge words force these to be exactly $`x,y`$. Now $`x\sim_i y`$ for all four labels of $`T\cup T'`$, contradicting Section 4. This proves the claim.

Consequently on $`B_0`$ all $`\mu_T`$ vanish except possibly the unique triple $`T=J`$ if $`|J|=3`$. Indeed the claim holds for every spatial clopen $`A\subset B_0`$ and rectangles suffice. In the remaining case each of the three projections of $`\mu_T`$ keeping the spatial point and two of the words vanishes there by (4). This too forces $`\mu_T`$ to vanish there, as follows.

Test a rectangle with spatial clopen inside $`B_0`$ and finitely many prescribed signs for $`T`$. At every point of its spatial clopen, at least one of the three labels has none of its prescribed cuts through the point, by the choice of anchors in Section 2. Its prescribed signs are determined in a whole neighbourhood by position. Partition the spatial clopen into finitely many clopen pieces inside such neighbourhoods. On each, the test either misses the support or, on the support, just tests the remaining two words. In the latter case the projection identity gives zero.

This contradicts $`M\cap B_0\ne\varnothing`$. Hence $`M`$ has an isolated point.

## 6. A cycle with exclusions at one point

Take an isolated point $`p`$ of $`M`$. For each $`T`$ with $`p\in M_T`$, Section 3 supplies a compact set $`D_T=L_T(s)`$ in which $`p`$ is nonisolated. The straddling exclusion holds for the entire triple. For any used label, its full word at $`p`$ is unique since it has a distinct partner. Over a spatial clopen isolating $`p`$ in $`M`$, each of these $`\mu_T`$ thus has support a single point, necessarily of value one in the sense of evaluation on the entire clopen times the word space. Equation (4) gives a nonzero ordinary mod-two two-cycle on the nine labels.

Keep a minimal nonempty subcycle and write $`m,t`$ for its numbers of vertices and triangles. Use the graph consisting of its vertices and edges. Translate $`p`$ to zero. Choose a limiting unit secant $`w_T`$ at zero from each $`D_T`$. As in [Section 5 of the closure argument](closures.md), $`u\cdot w_T>0`$ excludes every label of $`T`$ on an outside neighbourhood at $`u\in S`$, and a negative sign gives an inside exclusion. Indeed take a short secant and use it together with zero for straddling.

For almost every $`u`$ pick one label from each side's subpalette. These choices cannot both lie in a clique of the graph. A used vertex is excluded on at least one side, and the same holds for an edge as a whole. All choices below can be made measurably by first available label.

* A four-clique would give five marks, which is impossible.
* No edge $`ab`$ can have three common neighbours $`c,d,e`$. Otherwise mark first by any chosen label outside these five, using four marks. Where both choices are among the five, they must be two distinct members of $`\{c,d,e\}`$. Give this domain one further mark. Two palettes with this mark intersect since each contains two of three labels. This too is impossible.

Thus each used edge has exactly two incident triangles. Each vertex link is two-regular and has no triangle by the four-clique exclusion. Every vertex has degree at least four, so $`m\ge6`$. Also $`t\le18`$. Indeed the three vertex degrees of any triangle sum to at most $`2m`$, since each other vertex is adjacent to at most two of its vertices. Summing and noting that a vertex belongs to as many triangles as its degree gives

```math
 (3t)^2/m\le\sum_j d_j^2\le2mt,\qquad m\le9.
```

### Six vertices are impossible

If $`m=6`$, the missing edges form a matching. Fewer than three missing edges would leave a four-clique. Thus the graph is octahedral, and both possible triangles of every edge occur. By [Section 6 of the closure argument](closures.md), picking side labels gives the six marks consisting of the three outside labels and the three opposite pairs. Each opposite pair mark occurs on a positive fraction of directions by the area gap. In each such direction the signs of the eight secants, indexed by the eight choices of a vertex from each opposite pair, are the signs of that pair up to a common reversal. This gives exactly condition (1) of [the seven-support proof](seven.md).

Sections 1–6 of that proof rule out this configuration. They require only the stated secants, the common point and the straddling exclusions of the $`D_T`$. In particular connectedness of the original crossing sets there was used to **obtain** secants. It is unnecessary once the secants are given. The connected sets for the separate local filling argument in its Section 3 are constructed anew. No bound on $`V(p)`$ or near its unit sphere is used in this exclusion.

## 7. The separating shell for seven to nine vertices

We finish by extending [the shell proof](seven.md). Suppose $`7\le m\le9`$ and write $`F`$ for the at most two labels outside the graph.

At $`v\in S`$ let $`A,B`$ list the used labels occurring in positive volume arbitrarily near $`v`$ on the outside and inside respectively. A triangle meeting both lists must have $`D_T`$ entirely on the unit sphere about $`v`$. Indeed an outside approach gives $`\|v-x\|\ge1`$ for every $`x\in D_T`$ by straddling with zero. An inside approach gives the reverse inequalities. There are at most two such $`v`$ per triangle, since $`D_T`$ contains at least three distinct points. If these three are collinear there are none. Let $`P`$ consist of the directions where at least three triangles meet both lists. Then

```math
 |P|\le 2t/3\le12 .
```

Outside $`P`$ the two lists are disjoint since each vertex is on at least four triangles. We claim that if both are nonempty at least three graph vertices are on neither list. Suppose instead that $`R`$, the set of vertices on neither list, has size at most two.

There must be an edge between $`A`$ and $`B`$. Otherwise split the faces into two nonempty chains according to the side used. Each boundary is supported on at most the single edge within $`R`$ and must itself be a cycle, so both boundaries vanish, contrary to minimality. Take such an edge $`ab`$ with $`a\in A,b\in B`$. Its two triangles account for all possible triangles meeting both lists. Their third vertices must belong to $`R`$, since another edge across the lists would need two incident triangles and these two share only $`ab`$. Write the third vertices as $`c,d`$. Sum the remaining triangles meeting $`A`$ modulo two. Its boundary contains $`ac,ad`$, as the other triangles of these edges cannot meet $`B`$. The only possible further boundary edge is $`cd`$, since all other edges in this chain have both triangles in the chain. Its boundary must be a cycle, so $`cd`$ occurs. This gives a forbidden four-clique on $`a,b,c,d`$.

We have proved the following open patch conditions off $`P`$, after shrinking neighbourhoods and discarding null sets.

* In type A, one side uses only labels in $`F`$.
* In type B, each used graph label occurs on at most one specified side, and at most six physical labels occur in all, including $`F`$.

We detail the changes in applying [Sections 3–6 of the shell proof](seven.md) with these conditions.

1. **Type B fillings.** Use the full two-dimensional skeleton on the at most six labels of the patch. There is no triangle on $`F`$ to delete. Critical points are locally finite there by [Sections 2–3 of the closure argument](closures.md). The proof of the local fillings in [Section 3 of the shell proof](seven.md) applies up to its final contradiction. In detail, fill noncritical exceptional balls in their local complexes by collapsing to graphs. Around an isolated critical point compare shrinking inner spheres with outer spheres at a fixed positive scale in a patch without another critical point. If the inner boundary maps fail to extend to the full two-skeleton infinitely often, the annuli between the spheres give a nonzero integral two-cycle with straddling crossings for every participating triangle, by [Section 5 of the closure argument](closures.md). The full two-skeleton is simply connected as required there. The four-clique argument and minimum degree in Section 6 above use only that every participating edge is repeated, which also holds for the support of the integral cycle. This forces all six vertices and the octahedron, just ruled out independently of this step. Thus all the required fillings exist at sufficiently late stages.
2. **Smoothing and repair.** Split the $`m`$ graph labels by side and leave $`F`$ unsplit. There are $`9+m\le18`$ formal labels, so threshold $`1/20`$ still leaves a positive denominator. In type B this is just renaming locally. In type A any repair can use a cone to a formal graph label on the allowed side, preserving the one-side condition. As in [Section 4 of the shell proof](seven.md), outside shrinking exception balls about $`P`$, use finite covers with buffers, choose the thin shell, take sufficiently small inner scales in the type B fillings, and then sufficiently small smoothing scales. The repairs have summable total radii and the two boundary spheres can be kept free of repairs. The estimates there do not depend on the number of labels in the finite list.
3. **The separating set.** With $`U,W`$ the total out and in coordinates, take the zero set of $`\|x\|-1+U-W`$ in the shell of half-width $`t_n`$. The opposite boundary signs are unchanged. Retain the coordinates of $`F`$ and all out coordinates, nine in total. Their sum is at least $`(1-t_n)/2`$. Away from the exception balls, if only one side is used its total is at most $`t_n`$, so at most two retained coordinates exceed $`1/20`$ since $`|F|\le2`$. If both sides are used, type B leaves at most three positive coordinates and at least one is discarded. Thus the multiplicity-two cover by connected superlevel components at $`1/16`$ and its diameter bound $`1+o(1)`$ follow exactly as there.
4. **Area.** The [graph realization and area calculation](seven.md) now apply with no change. A graph on the covered part, with triangular interpolations at the exceptional points, gives a map of positive radial dot product on the entire separating set. By degree its normalization covers $`S`$. The graph has zero projected area, so triangles on $`P`$ with sides at most one must cover after projection. The hull of $`P`$ must contain the ball of radius $`\sqrt{2/3}`$. Its boundary triangulates into at most twenty faces, each of projected area less than $`3/5`$, insufficient for $`4\pi`$.

This last contradiction rules out the isolated degree and proves the theorem.
