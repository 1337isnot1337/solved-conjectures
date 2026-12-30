# Integer dilations and the star number of tilings by translates

OpenAI Codex and Cinna Davis · 26 December 2026

In a tiling of five-dimensional space by translates of one convex body, each tile meets at least 62 others. To count them, double each tile about its own center. We show that almost every point then belongs to exactly 32 enlarged tiles. Averaging this count near the center of any original tile gives the bound.

## 1. Statement and scope

Let $`K`$ be a convex body (a compact convex set with nonempty interior) in $`\mathbb R^d`$, $`d\ge1`$. Suppose the translates $`K+x`$, $`x\in X`$, cover space and have pairwise disjoint interiors. Such a body is centrally symmetric, as recalled below. Center $`K`$ at the origin, adjusting $`X`$ accordingly. Write

```math
s(x)=\#\{y\in X:(K+y)\cap(K+x)\ne\varnothing\},
\qquad S=\sup_{x\in X}s(x).
```

The **star number** $`S`$ counts the tile itself. Even a single common point counts, and the contacts can occur at different points.

**Theorem.** Suppose $`d\le5`$, or suppose $`K`$ is a zonotope in any dimension. For every positive integer $`m`$,

```math
\sum_{x\in X}\mathbf 1_{mK+x}(z)=m^d
\quad\text{for almost every }z\in\mathbb R^d.
\tag{1}
```

For **every** $`x\in X`$ we have $`s(x)\ge 2^{d+1}-1`$. Equality holds precisely when each nonempty intersection of $`K+x`$ with a different tile has dimension $`d-1`$. The bound is sharp in every dimension. The translation set need not be a lattice or periodic, and tiles need not meet face to face.

A zonotope is a finite Minkowski sum of segments. In this case (1) has a weighted version. For a full-dimensional zonotope and any locally finite set of centers with real weights of uniformly bounded total absolute value per unit ball, constant weighted multiplicity $`c`$ almost everywhere becomes $`m^d c`$ almost everywhere. The weights and centers stay fixed. The star bound above concerns ordinary tilings.

**The covering question.** Erdős and Rogers proposed $`S\ge 2^{d+1}-1`$ for coverings by closed sets of uniformly bounded diameter. They proved it in every dimension for **lattice coverings** by translates of a centrally symmetric convex body, allowing interior overlaps. See P. Erdős and C. A. Rogers, *The star number of coverings of space with convex bodies*, Acta Arithmetica 9 (1964), 41–45, <https://doi.org/10.4064/aa-9-1-41-45>. The conjecture and Theorem 1 appear on p. 41, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=1>. Their count on p. 42 includes the original body, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=2>.

The unrestricted conjecture fails. Allowing different tile shapes, OpenAI Codex and Cinna Davis constructed periodic convex tilings with $`S\le124\cdot2^{d-6}-1`$ for $`d\ge6`$, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/SIX.md>. There are also counterexamples with centrally symmetric tiles of several shapes for $`d\ge64`$, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/PROOF.md>. Here we require translates of **one** body and disjoint interiors. We do not settle arbitrary overlapping covers by translates, or the tiling question for general convex bodies in dimensions six and above.

## 2. From multiplicity to contacts

Assume (1) for $`m=2`$. Fix $`x\in X`$. The centers of its contacts are exactly the points of $`X\cap(x+2K)`$, since $`K-K=2K`$. Only $`x`$ is interior to this window. Indeed, a nonzero displacement in $`\mathop{\mathrm{int}}(2K)`$ gives a common interior point at the midpoint of the centers.

The translates of an open inball are disjoint, giving a uniform bound on the number of centers in a unit ball. Only finitely many centers are within distance one of the compact window. Thus for all sufficiently small shifts $`h`$, the window $`x+h+2K`$ still contains $`x`$ and acquires no new centers. For almost every such shift it contains exactly $`2^d`$ centers by (1) and symmetry.

Choose $`h`$ uniformly in a sufficiently small ball about zero. A center on the original boundary survives with probability at most $`1/2`$ by a supporting half-space. This probability is exactly $`1/2`$ in a facet interior, since locally only one inequality matters. At two or more incident facets the two distinct half-space conditions give probability strictly below $`1/2`$. There are only finitely many contacts, so a single radius suffices. Taking expectations gives

```math
2^d\le 1+\tfrac12(s(x)-1).
```

For a boundary displacement $`v=y-x`$, let $`A`$ be the face of $`K`$ containing $`v/2`$ in its relative interior. If $`w\in K\cap(K+v)`$, the two points $`w,v-w\in K`$ average to $`v/2`$, so both lie in $`A`$. Conversely a small relative ball in $`A`$ about $`v/2`$ belongs to the intersection by reflection. Thus the intersection has dimension $`\dim A`$, equal to $`d-1`$ exactly when the probability is $`1/2`$. The contact can occupy only part of a facet.

**Contacts of dimension $`d-1`$.** Call a different tile a hyperneighbor if its intersection with the fixed tile has dimension $`d-1`$. Count partial facets as well. Let $`H(x)`$ be the number of hyperneighbors and let $`L(x)`$ consist of the remaining contacting centers other than $`x`$. With $`p_y`$ denoting the survival probability above, we have

```math
2^d-1=\frac{H(x)}2+\sum_{y\in L(x)}p_y,
\qquad
H(x)\le 2(2^d-1)\le s(x)-1.
```

Indeed, $`0\lt p_y\lt1/2`$ for each term in this sum. Positivity follows because the tangent cone at any point of a full-dimensional polytope contains an open cone. The upper inequality on $`p_y`$ follows from the two supporting half-spaces. Equality in either contact bound holds exactly when $`L(x)`$ is empty. Thus the same computation gives the upper bound in Dolbilin's Problem 2 in the cases of our theorem. See [*Properties of Faces of Parallelohedra*](https://doi.org/10.1134/S0081543809030067), final conjecture, and [*Parallelohedra: a retrospective and new results*](https://www.mathnet.ru/eng/mmo535), Problem 2 on p. 274 of the Russian edition.

**Sharpness.** Erdős and Rogers credit Lebesgue's brick construction on p. 41. Here is an explicit version. Tile by $`[-1/2,1/2]^d`$ with centers given recursively by

```math
x_0=0,\qquad x_i=n_i+x_{i-1}/2\quad(1\le i\le d),\qquad n_i\in\mathbb Z.
```

Rounding successively gives coverage. The first differing integer coordinate prevents interior overlap. These centers form a lattice, so count at zero. For any other contacting center the first nonzero coordinate $`x_j`$ is $`\pm1`$. At each later step exactly two integers keep $`x_i\in[-1,1]`$, both giving $`0\lt |x_i|\lt1`$. The count is $`1+2\sum_{j=1}^d2^{d-j}=2^{d+1}-1`$.

## 3. Equations on faces

We use the classical necessary conditions for a translative tile. The body $`K`$ is a centrally symmetric polytope with centrally symmetric facets. For Minkowski's symmetry conditions see A. Magazinov, pp. 1–2, <https://arxiv.org/pdf/1509.08279#page=1>. The characterization of translative tiles by Venkov and independently McMullen applies even if the given tiling is not face to face. See P. McMullen, *Convex bodies which tile space by translation*, Mathematika 27 (1980), 113–121, <https://doi.org/10.1112/S0025579300010007>, and his acknowledgement of Venkov's earlier proof, Mathematika 28 (1981), 191, <https://doi.org/10.1112/S0025579300010238>.

Garber discusses the face-to-face convention and why it imposes no further restriction on the shape at <https://arxiv.org/pdf/1906.05193v6#page=5>. The center set in our argument remains the original set $`X`$.

Put $`\mu=\sum_{x\in X}\delta_x`$. We also use signed atomic measures $`\eta`$ satisfying the local finiteness and absolute weight bound in Section 1. Write $`\tau_v`$ for translation by $`v`$ and $`\Delta_v=I-\tau_v`$. For a polytope $`Q`$ of dimension $`k`$, write $`V_Q`$ for its parallel linear space and $`\sigma_Q`$ for relative volume on $`Q`$, with unit mass on a point. Thus $`\sigma_Q*\eta`$ is a locally finite weighted sum of translated face measures. The original tiling says that $`\sigma_K*\mu`$ is Lebesgue measure, since tile boundaries form a null set.

**Facet equations.** For each unoriented normal direction of a facet of $`Q`$ in $`V_Q`$, take the facets $`G,H`$ with those opposite normals. Use zero measure for a missing facet. Then $`\sigma_Q*\eta`$ is invariant under all translations in $`V_Q`$ if and only if

```math
(\sigma_G-\sigma_H)*\eta=0
\quad\text{for every such direction}.
\tag{2}
```

N. Gravin, S. Robins and D. Shiryaev proved the facet identity for translational multiple tilings and discussed its iteration in *Translational tilings by a polytope, with multiplicity*, Lemma 5.2 and the following discussion, <https://arxiv.org/pdf/1103.3163#page=15>.

To prove (2), take the distributional gradient along $`V_Q`$. Integration by parts in the affine span of $`Q`$ gives the sum of facet measures times their negative outward unit normals, convolved with $`\eta`$. Distinct normal classes give mutually singular measures. Each is carried by countably many parallel $`(k-1)`$-flats, and intersections with flats of a different class have smaller dimension. For an interval there is only one class. Thus the gradient vanishes exactly under (2). Vanishing is equivalent to invariance, by differentiating against translates of each smooth compactly supported test function along lines in $`V_Q`$.

**Recovering the constant.** Suppose (2) holds for both $`Q`$ and $`mQ`$ with the same $`\eta`$. Set $`f=\sigma_Q*\eta`$ and $`g=\sigma_{mQ}*\eta`$. For $`p\in Q`$, invariance along $`V_Q`$ gives

```math
\mathop{\mathrm{vol}}_k(Q)\,\tau_p g
=\sigma_Q*g
=\sigma_{mQ}*f
=m^k\mathop{\mathrm{vol}}_k(Q)\,\tau_{mp} f.
\tag{3}
```

The middle equality uses associativity with two compactly supported factors. Hence a zero convolution stays zero, and in full dimension a constant density is multiplied by $`m^k`$. The formula also holds for a point. All dilations here are about the ambient origin.

**Translated facets.** If $`H=G-t`$, (2) is equivalent to $`\sigma_G*\Delta_t\eta=0`$, since $`\Delta_{-t}=-\tau_{-t}\Delta_t`$. If we prove $`\sigma_{mG}*\Delta_t\eta=0`$, we get (2) for $`mG,mH`$ by the identity

```math
\bigg(\sum_{j=0}^{m-1}\tau_{jt}\bigg)\Delta_t=\Delta_{mt}.
\tag{4}
```

In particular, the first step dilates the face while keeping the difference vector fixed.

**Zonotopes.** Every face of a zonotope is a translate of the sum of the generating segments on which an exposing functional is constant. Each remaining segment contributes its maximizing endpoint. Opposite facets are therefore translates, and the facets are themselves zonotopes. By induction from a point, a zero convolution with any $`\eta`$ stays zero upon integer dilation. Indeed apply the induction to each facet with measure $`\Delta_t\eta`$, use (4), then (3). The same argument starting with constant density proves the weighted assertion. We will also use this zero-convolution argument for intervals and centrally symmetric polygons, whose opposite sides are translates.

## 4. Separating contacts by packing

Let $`Q`$ be a positive-dimensional face of $`K`$, possibly $`K`$ itself. Call a facet $`G`$ of $`Q`$ **paired in** $`Q`$ if there is a facet $`B`$ of $`K`$ with

```math
G=Q\cap B,\qquad Q\cap(-B)\ne\varnothing.
\tag{5}
```

Write $`-B=B-t`$ by facet symmetry. A functional exposing $`Q`$ attains its maximum on both $`B`$ and $`-B`$. Its maximizing sets there are translates, so $`H=Q\cap(-B)=G-t`$. This is the opposite facet of $`Q`$, and $`t\in V_Q`$ is uniquely determined by the bounded pair $`G,H`$. For $`Q=K`$ use the zero functional.

Suppose translates of opposite facets $`G+x,H+y`$ with $`x,y\in X`$ meet in both relative interiors. Then $`x\ne y`$. Separate the two full tiles by a hyperplane through that point. After removing the translations, the separating functional attains its maximum on all of $`G`$ and minimum on all of $`H`$ by relative interior. It varies on $`Q`$. Its maximum face in $`K`$ is the intersection of the facets containing that face, so one such facet $`B`$ misses part of $`Q`$. The minimum face lies in $`-B`$ by symmetry. Since $`B,-B`$ are disjoint and both meet $`Q`$, their intersections with $`Q`$ are proper faces containing $`G,H`$ respectively. They must equal those facets. This proves (5).

Now let $`\nu=\Delta_a\mu`$ for any vector $`a`$, and suppose $`\sigma_Q*\nu=0`$. We obtain

```math
\begin{aligned}
\sigma_G*\nu&=0 &&\text{if }G\text{ is unpaired in }Q,
\\ \sigma_G*\Delta_t\nu&=0 &&\text{if }G\text{ is paired in }Q\text{ by }t.
\end{aligned}
\tag{6}
```

For an unpaired facet with an opposite, $`\sigma_G*\mu`$ and $`\sigma_H*\mu`$ are mutually singular by the preceding separation and the null relative boundaries of the facets. For vertices the copies are disjoint. By (2) their difference is invariant under translation by $`a`$. Uniqueness of its positive and negative parts gives invariance of each measure separately. A lone facet and a paired facet give (6) directly from (2).

We apply (6) only to a **single** difference of $`\mu`$. Positive terms of $`\Delta_b\Delta_a\mu`$ can come from two different shifts of the tiling, with no packing condition between them.

**Dimensions through four.** For a face $`Q`$ of dimension at most two, $`\sigma_Q*\nu=0`$ implies $`\sigma_{mQ}*\nu=0`$. For a polygon apply the signed interval result to the two cases of (6), telescope paired sides by (4), and use (3). The same implication holds for a centrally symmetric three-face. Its unpaired facets use the polygon case just proved. Each paired facet is centrally symmetric, because its opposite is both its translate and its reflection through the center of the three-face. Thus the signed polygon argument of Section 3 applies even with the extra difference in (6).

At the top level each facet $`F`$ of $`K`$ has opposite $`F-a`$, so (2) gives $`\sigma_F*\Delta_a\mu=0`$. For $`d\le4`$ the centrally symmetric facets have dimension at most three. Dilate their zero equations as above, apply (4) to each pair and use (3) on $`K`$. This proves (1) through dimension four.

## 5. Voronoi coordinates in dimension five

In dimension five a facet of $`K`$ has dimension four. We need to handle its three-dimensional facets without assuming they are centrally symmetric. Section 6 treats these three-faces with a single difference of $`\mu`$. Section 7 shows how to use the same argument when two differences arise.

We use A. Garber, *Voronoi conjecture for five-dimensional parallelohedra*, Inventiones Mathematicae (2025), <https://doi.org/10.1007/s00222-025-01325-0>. See the formulation on p. 3, <https://arxiv.org/pdf/1906.05193v6#page=3>, Definition 2.1 on p. 5, <https://arxiv.org/pdf/1906.05193v6#page=5>, and Theorem 4.1 on p. 12, <https://arxiv.org/pdf/1906.05193v6#page=12>.

Garber's theorem makes $`K`$ affinely equivalent to a lattice Voronoi cell. After centering, the map is linear, so it preserves (1) in transformed coordinates, as well as contacts and their dimensions. We may therefore take

```math
K=\{z:2z\cdot t\le |t|^2\text{ for every }t\in\Lambda\},
\qquad
B_t=\{z\in K:2z\cdot t=|t|^2\},
```

where $`\Lambda`$ is a full lattice. The lattice describes the shape of $`K`$. The measure $`\mu`$ still uses the given centers $`X`$.

Call a nonzero $`t\in\Lambda`$ **active** at $`z\in K`$ if $`z\in B_t`$, and a **facet vector** if $`B_t`$ is a facet. Every facet arises this way. At a tie between $`0`$ and $`t`$ as nearest sites, subtracting $`t`$ gives a tie between $`-t`$ and $`0`$, and conversely. Thus $`B_t-t=-B_t`$, and $`B_t`$ is symmetric about $`t/2`$. In (5) with $`B=B_t`$, the pairing vector $`t`$ lies in $`V_Q`$ and points normally outward from $`Q`$ at $`G`$.

**An edge period.** Suppose $`\nu=\Delta_a\mu\ne0`$ and $`\sigma_J*\nu=0`$ for an edge $`J=[z,z+w]`$ of $`K`$. Differentiating along the edge gives $`\Delta_w\nu=0`$. A nonzero atom and its translate by $`w`$ have equal sign, so they both belong to $`X`$ or both to $`X+a`$. In either case two centers in $`X`$ differ by $`w`$. Their copies of the two endpoints of $`J`$ meet. Apply the separation argument of Section 4 to $`Q=J`$. The endpoints are paired, so their difference is a facet vector up to sign. At each endpoint we have an active facet vector parallel to the edge that is a period of $`\nu`$.

## 6. A lemma for three-dimensional faces

Let $`R`$ be any three-dimensional face of $`K`$ and let $`\nu=\Delta_a\mu`$ satisfy $`\sigma_R*\nu=0`$. We prove that for each facet $`L`$ of $`R`$ paired in $`R`$ by $`b`$,

```math
\sigma_{mL}*\Delta_b\nu=0.
\tag{7}
```

It follows that $`\sigma_{mR}*\nu=0`$. Indeed, (7) gives the paired facet equations by (4), and the unpaired facets use (6) and the polygon case of Section 4. Then (3) applies.

Put $`T=\Delta_b\nu`$. We know $`\sigma_L*T=0`$ by (6). Take $`T\ne0`$, so $`b`$ is not a period of $`\nu`$. For the polygon $`L`$, lone edges and pairs of equal-length parallel edges satisfy the dilated equations by Section 3. If two opposite edges separately have zero convolution with $`T`$, the interval calculation again suffices. It remains to treat opposite parallel edges $`E,H`$ of unequal lengths, with $`E`$ shorter, for which

```math
\sigma_E*T=\sigma_H*T\ne0.
\tag{8}
```

We will align endpoints of these edges by a period of $`T`$. The difference of the aligned intervals will then be a single interval.

### 6.1. The neighboring facets are paired

Choose a vertical unit vector $`e`$ along the edges. Set $`V=V_R`$, $`U=V\cap e^\perp`$ and let $`\pi`$ be orthogonal projection onto the horizontal plane $`U`$. Each vector $`t\in\Lambda\cap U`$ satisfies $`t\cdot z=t\cdot\pi z`$. Its Voronoi inequality thus holds on $`\pi K`$, with equality precisely over projections of $`B_t`$.

Put $`D=\pi R`$ and denote the projections of $`E,H`$ by $`p,q`$. Since $`b\in U`$, the side of $`D`$ supported by $`b`$ is $`\pi L=[p,q]`$. The fibers in $`R`$ over the endpoints are exactly $`E,H`$, the two extreme edges in this projection of $`L`$. The paired facet $`L-b`$ supplies $`p-b,q-b\in D`$.

Let $`S`$ be the other facet of $`R`$ at $`E`$. It projects to the other side of $`D`$ at $`p`$, since its plane contains the vertical direction and its normal in $`V`$ is independent of $`b`$.

Suppose $`S`$ is unpaired in $`R`$. Then $`\sigma_S*\nu=0`$ by (6). The edge $`E`$ must be paired in $`S`$, since otherwise $`\sigma_E*\nu=0`$ would contradict (8). Its pairing vector $`u`$ lies in $`\Lambda\cap U`$. Its inequality is tight at $`p`$ and $`p-u\in\pi S`$. We cannot have $`u=b`$, since (6) would give $`\sigma_E*T=0`$. Two parallel nonzero vectors satisfying the Voronoi equality at the same point coincide, so $`u,b`$ are independent.

Consequently $`u\cdot(q-p)\lt0`$, since the $`u`$-inequality cannot also be tight at $`q`$. Also $`u\cdot b\gt0`$, since $`p-u`$ lies on the other side at $`p`$, strictly inside the $`b`$-half-plane. In the orthogonal basis $`q-p,-b`$ of $`U`$, both coefficients of $`-u`$ are positive. Thus the segment from $`p`$ toward $`p-u`$ immediately enters the interior of the triangle with vertices $`p,q,p-b`$ in $`D`$. This contradicts support along $`\pi S`$.

Hence $`S`$ is paired in $`R`$. The argument at $`H`$ also applies, since it used only nonvanishing in (8).

### 6.2. Which lattice inequalities can be tight?

Write $`r`$ for the pairing vector of $`S`$ in $`R`$. Now $`b,r\in\Lambda\cap U`$ are outward normals of the two sides of $`D`$ at $`p`$. At each endpoint of $`[p,q]`$ the second independent support also holds for $`\pi K`$, since the corresponding facet vector lies in $`U`$. Thus the $`b`$-side of $`\pi K`$ cannot extend past either endpoint. It is $`\pi B_b=[p,q]`$, centrally symmetric about $`b/2`$. In particular $`p+q=b`$.

We have $`p-r\in D`$, hence $`b\cdot r\ge0`$. If equality held, $`p-r`$ would lie on $`[p,q]`$ and on the opposite $`r`$-support, so it would be $`q`$. Translation by $`-r`$ would carry the entire fiber $`E`$ to $`H`$, since those fibers lie in the paired facets $`S,S-r`$ respectively. This contradicts their unequal lengths. Thus $`b\cdot r\gt0`$.

The only nonzero vectors of $`\Lambda\cap U`$ satisfying the Voronoi equality at $`p`$ are $`b,r`$. To see this, first observe that they form a basis of this planar lattice. The circle centered at $`p`$ through $`0,b,r`$ has no lattice point of the plane strictly inside, by the inequalities on $`\pi K`$. If the basis claim failed, reduction modulo $`b,r`$ would give a nonzero lattice point $`u=\alpha b+\beta r`$ with $`0\le\alpha,\beta\lt1`$. Either $`u`$ or $`b+r-u`$ lies in the triangle $`0,b,r`$ away from its vertices, strictly inside the circle.

Any nonzero vector of this planar lattice giving equality supports $`D`$ at $`p`$, so it belongs to the cone generated by the incident normals $`b,r`$. Write it as $`jb+kr`$ for nonnegative integers $`j,k`$. Its excess squared distance to $`p`$ over that of zero is

```math
j(j-1)|b|^2+k(k-1)|r|^2+2jk\, b\cdot r.
```

This vanishes only for the sites $`0,b,r`$. Subtracting $`b`$ shows that the nearest sites of the planar lattice to $`p-b`$ are $`-b,0,r-b`$.

### 6.3. An endpoint and a horizontal facet

For $`v\in\pi K`$ let $`I(v)`$ be the interval of heights $`e\cdot z`$ of points $`z\in K`$ with $`\pi z=v`$. The interval $`I(p)`$ contains the heights of $`E`$ and also those of $`b-H`$, since $`B_b=b-B_b`$ and $`b-q=p`$. The second interval is longer. At least one endpoint $`x`$ of $`E`$ therefore has height strictly interior to $`I(p)`$. The entire fiber in $`K`$ above $`p`$ lies in $`B_b`$, and translation by $`-b`$ carries it bijectively to the fiber above $`p-b`$. Thus $`x-b`$ also has interior height there.

At either endpoint so obtained, an active facet vector in $`V`$ must lie in $`U`$. Indeed a nonzero vertical component would force an extreme height at that fixed projection. The possible vectors in $`V`$ at $`x`$ are therefore $`b,r`$, and at $`x-b`$ they are $`-b,r-b`$. Since $`b`$ is not a period of $`\nu`$, at most one of $`r,r-b`$ can be a period. Choose the endpoint where none of the possible vectors is a period.

If we choose $`x-b`$, replace $`L,E,H`$ by their translates by $`-b`$, reverse $`b`$ and relabel the projections and endpoint. The new $`T`$ is $`-\tau_{-b}T`$, so this just translates and changes the sign of both sides of (8), and likewise of its dilated version. In the resulting notation there are at most two active facet vectors in $`V`$ at $`x`$. They are horizontal, include $`b`$, and neither preserves $`\nu`$.

Take a facet $`C`$ of $`R`$ through $`x`$ missing part of $`E`$. Such a facet exists because the facets through a vertex intersect in that vertex. Its normal in $`V`$ has nonzero vertical component, or the supporting plane would contain $`E`$. It cannot be paired in $`R`$, so $`\sigma_C*\nu=0`$ by (6).

Both incident edges of the polygon $`C`$ at $`x`$ are paired in $`C`$. An unpaired edge would have zero convolution with $`\nu`$ by (6), giving an active period in $`V`$ at $`x`$ by Section 5. The two independent pairing vectors are horizontal and span $`V_C`$. Thus $`C`$ is horizontal, and one of the two vectors must be $`b`$.

Let $`J`$ be the edge of $`C`$ paired by $`b`$ at $`x`$. Its projection starts at $`p`$ along $`[p,q]`$. If it ended in the open segment, the only active facet vector in $`U`$ there would be $`b`$. Indeed a supporting linear functional maximal at an interior point of the segment is maximal on the whole segment. The other edge of $`C`$ at that endpoint has a different normal, so it would be unpaired and give an active period in $`V_C=U`$, impossible. Thus $`J`$ joins $`x`$ to a point $`y\in H`$. The two points are both top endpoints or both bottom endpoints, since $`C`$ supports $`R`$ horizontally.

By (6), $`\sigma_J*T=0`$. Differentiating along $`J`$ gives $`\Delta_{y-x}T=0`$. Translate $`H`$ by $`x-y`$ and $`mH`$ by $`m(x-y)`$ without changing their convolutions with $`T`$. Now the two original intervals extend from the same endpoint in the same direction. Subtracting in (8) leaves a single interval with zero convolution, since endpoints have length zero. Its integer dilate also has zero convolution by Section 3. This proves $`\sigma_{mE}*T=\sigma_{mH}*T`$. All the facet equations for $`mL`$ now hold, proving (7) by (3).

## 7. Completing the proof in dimension five

Let $`F=B_a`$ be a facet of $`K`$, so $`\sigma_F*\Delta_a\mu=0`$. An unpaired facet of $`F`$ has the same zero equation by (6) and we can dilate it by Section 6. For a facet $`G`$ paired in $`F`$ by $`b`$, we have

```math
G=B_a\cap B_b,\qquad a\cdot b=0,\qquad
\sigma_G*\Delta_a\Delta_b\mu=0.
\tag{9}
```

Indeed $`b\in V_F`$, and differences commute. The three-face $`G`$ is centrally symmetric because its opposite in $`F`$ is both a translate and a central reflection of it.

For a centrally symmetric polygonal facet of $`G`$, its opposite is a translate. Section 3 gives the dilated pair equation using the signed polygon result and (4). For a facet $`L`$ of $`G`$ lacking central symmetry we will prove separately that

```math
\sigma_{mL}*\Delta_a\Delta_b\mu=0.
\tag{10}
```

To do so we find another three-face through $`L`$ on which we can work with just one difference.

### 7.1. Nearest lattice sites

For a face $`A`$ of $`K`$, take $`z`$ in its relative interior. The dual polytope $`D_A`$ is the convex hull of the nearest sites of $`\Lambda`$ to $`z`$. These are $`0`$ and the vectors whose inequalities are tight throughout $`A`$. All are vertices by strict convexity of the sphere. Their span has dimension $`5-\dim A`$ because the active equalities cut out the affine span of $`A`$.

The faces of $`D_A`$ containing $`0`$ correspond in reverse order to the faces of $`K`$ containing $`A`$. Indeed for a small displacement $`h`$, only sites tied at $`z`$ can remain nearest, by local finiteness. Comparing squared distances selects exactly the sites maximizing $`h\cdot u`$ on $`D_A`$. Every face containing zero is obtained by scaling an exposing vector down, and conversely one can move from $`z`$ toward a relative interior point of any face containing $`A`$. The active equalities recover that face. In particular edges at zero correspond to facets of $`K`$ containing $`A`$.

In any affine plane spanned by tied sites there are at most four such sites. Differences lie in the rank-two lattice parallel to the plane obtained by intersecting its direction space with $`\Lambda`$. Two sites congruent modulo twice this lattice would have a lattice midpoint strictly closer to $`z`$. The four classes give the bound.

By (9) the sites $`0,a,b,a+b`$ all tie at $`G`$. They exhaust $`D_G`$ by the planar bound. Thus $`D_L`$ is a three-polytope with this rectangle as a facet. All its facets are triangles or quadrangles. We give the incidence argument we need directly, using the dual form of the count in [Magazinov, Section 3, equations (1)–(3)](https://arxiv.org/pdf/1509.08279#page=3). For Delaunay's full classification in codimension three, see A. Magazinov, *On Delaunay's classification theorem on faces of parallelohedra of codimension three*, Theorem 1.1, <https://arxiv.org/pdf/1509.08279#page=2>.

### 7.2. A triangle at the origin

Every pair of distinct vertices $`u,v`$ of $`D_L`$ lies in a proper common face. In fact $`(K+u)\cap(K+v)`$ contains $`L`$ and is centrally symmetric about $`(u+v)/2`$. Since $`L`$ lacks central symmetry, there is a point $`w`$ of this intersection outside $`L`$. With $`z\in\mathop{\mathrm{relint}}L`$, both $`u,v`$ maximize the functional $`w-z`$ on $`D_L`$ by comparison of squared distances. If the functional were constant there, $`w`$ would be tied at all those sites, including zero. They would all be nearest since $`u`$ is nearest at $`w`$. Then $`w\in K`$ with all equalities defining $`L`$, a contradiction.

Let $`n,e,f,q`$ count the vertices, edges, facets and quadrangular facets of $`D_L`$. Each nonadjacent pair is a diagonal of exactly one quadrangle, since two distinct facets cannot share nonadjacent vertices. Counting pairs and edge incidences and applying Euler's formula gives

```math
\binom n2=e+2q,\qquad 2e=3f+q,\qquad n-e+f=2.
```

Hence $`q=(n-3)(n-4)/2`$ and $`f=2n-4-q`$. There is a rectangle, so $`1\le q\le f`$ forces $`n=5`$ or $`6`$.

For five vertices the polytope is a pyramid over the rectangle. For six vertices it has nine edges, so each vertex has degree three. Each has two nonneighbors and hence lies on exactly two quadrangles, one for each nonneighbor, and one triangle. In either case zero has degree three and lies on a triangle. Let $`c`$ be its third neighbor besides $`a,b`$. Interchanging $`a,b`$ if necessary, the triangle has vertices $`0,a,c`$. This interchange is allowed because each facet of $`K`$ has its own first difference equation and (9) is symmetric in $`a,b`$.

### 7.3. The last facet equations

Exactly three facets of $`K`$ contain $`L`$, namely $`B_a,B_b,B_c`$. The three-face $`R=B_a\cap B_c`$ has the triangle $`0,a,c`$ as dual by the face correspondence. It is unpaired in $`B_a`$, since a pairing would give a rectangle as in (9). Hence $`\sigma_R*\Delta_a\mu=0`$ by (6).

If $`L`$ is unpaired in $`R`$, (6) gives $`\sigma_L*\Delta_a\mu=0`$. Dilate this by the polygon argument of Section 4, then apply $`\Delta_b`$ to get (10). If $`L`$ is paired in $`R`$, only $`B_b`$ can supply the pairing, since the other two facets contain all of $`R`$. Now (7) gives (10) directly.

Thus every facet equation holds for $`mG`$ with measure $`\Delta_a\Delta_b\mu`$. By (3), $`\sigma_{mG}*\Delta_a\Delta_b\mu=0`$. Apply (4) in $`b`$ to the paired facets of $`F`$ and Section 6 to the unpaired ones. This gives all the equations for $`mF`$, so (3) yields $`\sigma_{mF}*\Delta_a\mu=0`$. Telescope in $`a`$ at each facet of $`K`$. Finally (3) on $`K`$ gives (1) with density $`m^5`$. By Section 2 each tile meets at least **62 other tiles**, or **63 including itself**.

## Authorship and citation

OpenAI Codex developed and wrote this proof. It is a written mathematical argument, without external refereeing. A partial [Lean formalization](FORMALIZATION.md) was added later. We make no claim of priority.

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *Integer dilations and the star number of tilings by translates* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/TRANSLATES.md> and <https://itsdavis.com/>. Please credit the original authors of the covering problem and the geometric results used above. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
