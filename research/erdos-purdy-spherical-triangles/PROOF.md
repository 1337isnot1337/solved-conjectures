# Similar Euclidean triangles on a round two-sphere

OpenAI Codex and Cinna Davis

**Theorem.** Let $`P`$ be any set of $`n`$ points on a round two-sphere of positive radius, and let $`\Delta`$ be a nondegenerate Euclidean triangle. For every $`\epsilon>0`$,

```math
 \#\{U\subseteq P: |U|=3,\ U\text{ forms a triangle similar to }\Delta\}
 \le C_\epsilon n^{12/7+\epsilon}.
```

The constant depends only on $`\epsilon`$. Lengths are straight chords. We count all scales and allow reflections. Both the sphere and the shape may vary with $`n`$.

Erdős and Purdy asked how large a family of pairwise similar triangles one can find among $`n`$ points in Euclidean space. The theorem addresses the case where all sites belong to a common two-sphere. It gives no bound of this order for a union over all isosceles shapes. See *Some Extremal Problems in Geometry*, §4, p. 251, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>.

## How the count works

After labeling the vertices and choosing an orientation, a pair $`x,y`$ usually determines the third site $`z`$. For two triangles sharing $`y`$, we can therefore regard $`(z,z')`$ as a point on a surface parametrized by $`y`$ and indexed by $`(x,x')`$. We will count only pairs close in the sense of a partition, on both the $`x`$ and the $`z`$ sides. With $`O(M)`$ parts there are $`O(n^2/M)`$ candidate points and as many candidate surfaces in four dimensions.

The surfaces need not be pairwise transverse. A differential test in each direction will bound the size of a family with pairwise nontransverse tangents at one point, provided the selected incidences pass both tests. A test can fail along a curve of inputs $`y`$. If the same curve occurs for a two-dimensional family of site pairs, rotation symmetry forces it to be a circle. We count the triangles responsible for the circles containing many sites before making the partition.

## 1. Geometric and counting preliminaries

Work in the affine three-space of the sphere, translate its center to the origin and scale its radius to one. Write $`S=S^2`$. Use stereographic charts with poles outside the finite sets under consideration. Coordinates in these charts are rational in both directions. We use $`O`$ and $`\ll`$ with absolute constants unless subscripts indicate dependence.

Here are the facts about semialgebraic sets used below. Complexity is bounded when the numbers of variables, polynomial tests and Boolean operations, and the degrees, are bounded. Coefficients are arbitrary. Treat all coefficients and shape parameters as variables before specializing. Quantifier elimination then gives uniform descriptions for projections and for relations defined with a bounded number of quantifiers. In a fixed family, the sets of parameters for which the fiber has a specified dimension are semialgebraic. Over such a set the dimension of the total space is the dimension of the base plus the fiber dimension. There is a uniform bound for the number of connected components of a fiber, in particular for its isolated points even if it has other components.

These facts follow from Tarski–Seidenberg and Hardt's finite semialgebraic trivialization applied to coordinate projections. On each trivializing piece the map is a product projection. Use the maximum over the finitely many pieces and the finiteness of the number of components of a semialgebraic set. We also use that a positive-dimensional semialgebraic set contains a regular smooth arc, by cell decomposition. See A. Seidenberg, *A New Decision Method for Elementary Algebra*, <https://doi.org/10.2307/1969640>, R. Hardt, *Semi-Algebraic Local-Triviality in Semi-Algebraic Mappings*, <https://doi.org/10.2307/2374240>, and M. Coste, *An Introduction to Semialgebraic Geometry*, Theorems 2.6 and 4.1 and the dimension discussion following the latter, <https://arxiv.org/pdf/2611.31550#page=29> and <https://arxiv.org/pdf/2611.31550#page=63>.

A planar semialgebraic set of dimension at most one lies on a nonzero polynomial of bounded degree for bounded complexity. Multiply the nonconstant, nonzero tests in a quantifier-free description after specialization. Off their zero sets membership is locally constant, so no such point belongs to the set. The empty set allows the constant polynomial 1. We use planar Bézout in the form that coprime real polynomials of degrees $`d,e`$ have at most $`de`$ common real zeros. In particular an irreducible curve has at most $`d(d-1)`$ singular points, using a nonzero partial derivative. See Kaplan, Matoušek and Sharir, Theorem 2.4, <https://arxiv.org/pdf/1102.5391#page=4>.

**Fixed dot products.** For $`m`$ sites on one copy of $`S`$ and $`l`$ sites on another, the number of pairs with a given dot product is

```math
 O\big((ml)^{2/3}+m+l\big).
```

Indeed the relation in two planar charts has bounded complexity. It contains no $`K_{3,3}`$, since among three distinct unit vectors two are independent, and the corresponding two plane conditions on the other site leave at most two points on $`S`$. Apply Fox, Pach, Sheffer, Suk and Zahl, *A semi-algebraic version of Zarankiewicz's problem*, Theorem 1.1, formula (1), <https://arxiv.org/pdf/1407.5705#page=2>. This includes zero dot product, repeated use of the same site set on both sides, and the endpoints $`\pm1`$.

## 2. Signed completion and its differential

Label $`\Delta`$ so the angles in roles $`x`$ and $`z`$ are both non-right. Write the following constants using the reference lengths,

```math
 k=\frac{|x-z|^2}{|x-y|^2},\qquad
 \lambda=\frac{|y-z|^2}{|x-y|^2},\qquad
 d=1-k-\lambda,\qquad
 \mu=\frac{d^2}{k\lambda}=4\cos^2\angle z,\qquad h_0=\mu/2-1.
```

In particular $`k,\lambda>0`$, $`d\ne0`$ and $`0<\mu<4`$. The same letters $`x,y,z`$ will now denote sites. With $`h=x\cdot y`$ the shape conditions are

```math
 x\cdot z=1-k(1-h),\qquad y\cdot z=1-\lambda(1-h). \qquad (1)
```

Set $`W=z-ky-(1-k)x`$. Expansion gives $`x\cdot W=0`$, $`y\cdot W=d(1-h)`$ and $`|W|^2=2k\lambda(1-h)`$. Thus $`h=-1`$ is impossible. For $`-1<h<1`$ expand in the orthogonal pair $`y-hx,x\times y`$ to get

```math
 W=\frac{d(y-hx)\ \pm\sqrt{2k\lambda(1+h)-d^2}\,(x\times y)}{1+h}. \qquad (2)
```

Conversely these expressions give unit $`z`$ satisfying (1), by the three identities for $`W`$. Necessarily $`h\ge h_0`$. At equality there is one completion, so §1 bounds all such triples by $`O(n^{4/3})`$. These are exactly the triples with linearly dependent radius vectors. This includes the possibility of an antipodal pair in another role.

Call a triple **strict** when its three vectors are independent. On $`h_0<h<1`$ the two branches are distinguished by the sign of $`\det(x,y,z)`$. Fix one sign and denote the resulting function by $`z=G_x(y)`$. Any named pair in a strict triple determines the scale. The missing site is on two independent planes, and reflection in the span of the given vectors exchanges the two solutions on $`S`$ and reverses the determinant. Thus each signed completion is unique, including completion in a right-angle role. It is real analytic on its open domain, since the projection of the solution into that span is obtained by solving a nonsingular linear system and the nonzero normal coordinate is a signed square root. This gives analytic inverses onto open images for each partial map of $`G`$.

In particular we may reverse the roles $`x,z`$ and use a map $`x=\widetilde G_z(y)`$ with the corresponding permuted sign. Its ratios are $`k/\lambda,1/\lambda`$ and its parameter is $`4\cos^2\angle x`$. Both directions admit the following calculation, possibly with different parameters.

For fixed $`x`$ introduce a tangent-plane coordinate $`q_x(y)=-W/d`$ in $`x^\perp`$. Equivalently, put

```math
 w=\frac{\mu}{1+h},\qquad \eta=\sigma\sqrt{w(2-w)},\qquad
 q_x(y)=\frac{-w(y-hx)+\eta(x\times y)}{\mu}.
```

Here $`\sigma`$ is the branch sign of (2) multiplied by $`-\mathrm{sgn}(d)`$. Define the linear maps $`H_G=(D_yG)^{-1}D_xG`$ and $`H=(D_yq_x)^{-1}`$ from $`x^\perp`$ to $`y^\perp`$. We claim

```math
 H_G=-\frac{\lambda}{d} H. \qquad (3)
```

Indeed for $`a\perp x`$ put $`V=H_G a`$ and $`U=D_xG[a]=D_yG[V]`$. Differentiating (1) separately gives

```math
 x\cdot U=k a\cdot y-a\cdot z=k x\cdot V,\qquad
 y\cdot U=\lambda a\cdot y,\qquad
 z\cdot V+y\cdot U=\lambda x\cdot V.
```

It follows that $`z\cdot V=-(\lambda/k)a\cdot z`$. Using $`z\cdot U=y\cdot V=0`$, the three scalar products of $`U-kV`$ with $`x,y,z`$ agree with those of $`\lambda a`$. Independence gives equality. Consequently $`D_yq_x[V]=-(\lambda/d)a`$, which also proves invertibility and (3).

Write $`h=\cos\theta`$, $`r=\sin\theta`$. At $`x`$ take the oriented orthonormal frame starting with $`(y-hx)/r`$, and at $`y`$ its parallel transport along the short meridian. In these frames $`q_x`$ has coordinates $`r(-w,\eta)/\mu`$ at $`x`$. Put $`c=(w^2-\mu)/\eta`$. Differentiation in $`\theta`$ gives $`(rw)'=w`$ and $`(r\eta)'=-c`$, using $`w'=rw/(1+h)`$ and $`\eta'=(1-w)w'/\eta`$. The second unit derivative rotates the frame at $`x`$ at speed $`1/r`$. Hence

```math
 D_yq_x=\frac1\mu\begin{pmatrix}-w&-\eta\\-c&-w\end{pmatrix},\qquad
 H=N_\sigma(h)=\begin{pmatrix}-w& \eta\\c&-w\end{pmatrix},\qquad \det H=\mu, \qquad (4)
```

since $`w^2-\eta c=\mu`$. The determinant is computed in oriented orthonormal frames. No estimate for the size of these matrices will be needed.

## 3. Two triangles with a common input

For an ordered pair $`(a,b)`$ of sites in the $`x`$ role, consider the list

```math
 y\longmapsto (G_a(y),G_b(y))
```

on the common strict domain. A reverse list uses two sites in the $`z`$ role and $`\widetilde G`$. In either direction the relative matrix in fixed oriented orthonormal frames at the two sites is

```math
 L(y)=H_G(b,y)^{-1}H_G(a,y)=H(b,y)^{-1}H(a,y),\qquad \det L(y)=1.
```

The scalar in (3) cancels. The frame at $`y`$ cancels too. Consider the map between spaces of dimension eight,

```math
 \Phi(a,b,y,v)=(G_a(y),G_b(y),G_a(v),G_b(v)).
```

Its derivative is singular exactly when $`\det(L(y)-L(v))=0`$. Indeed in a kernel vector,

```math
 \dot y=-H_G(a,y)\dot a=-H_G(b,y)\dot b,\qquad
 \dot v=-H_G(a,v)\dot a=-H_G(b,v)\dot b.
```

Thus $`\dot b=L(y)\dot a=L(v)\dot a`$, and a nonzero $`\dot a`$ satisfying this equality supplies the whole vector. For prescribed outputs the number of full-rank preimages is $`O(1)`$. Each is isolated by local invertibility, and §1 applies to this semialgebraic family.

Define $`B(a,b)`$ to consist of those common strict inputs $`y`$ at which $`dL`$ has rank less than two or, in local coordinates, there exists a real $`u\ne0`$ with

```math
 \det(dL[u])=0,\qquad d^2L[u,u]\in\mathrm{im}\,dL. \qquad (5)
```

Here $`dL`$ takes values in the four-dimensional space of matrices. Reparametrization adds only a first-derivative term to the second derivative after transforming $`u`$. Frame changes multiply $`L`$ on each side by constant invertible matrices. Thus $`B`$ is intrinsic and equivariant under rotations. It has bounded semialgebraic complexity by (2)–(4) and §1, using finitely many charts. We call a list entry **good** if it lies outside $`B`$, and **bad** otherwise.

**List bound.** In any selection of good entries, at most an absolute constant can be pairwise singular for $`\Phi`$. Consequently if $`k_1`$ entries are selected and $`g`$ unordered pairs among them have full rank, then

```math
 k_1^2\ll k_1+g. \qquad (6)
```

To prove this, multiply the relative matrices in a nonempty pairwise singular family on the left by the inverse of one of them. They now include $`I`$ and have determinant one. Every difference $`D`$ from $`I`$ has determinant zero and trace zero, by expanding $`\det(I+D)`$. Each nonzero $`D`$ therefore has equal kernel and image, a line. For two different such lines, $`D_1-D_2`$ is invertible, since a vector in its kernel must map to zero under both maps. For one fixed line the maps annihilating it and taking values in it form a one-dimensional space. Thus the original matrices all belong to an affine line of rank-one direction, allowing all matrices to coincide.

The good preimage of any such line is finite. Otherwise it contains a regular smooth arc. Its image has nonzero tangent by immersion, so the line direction is in $`\mathrm{im}\,dL`$ and has determinant zero. The image acceleration is along the same line. Subtracting the first-derivative term from the acceleration gives (5), a contradiction. The finite bound is uniform by §1, with the line included as a parameter. If the bound is $`s`$, every subset of $`s+1`$ entries contains a full-rank pair. Counting these subsets by such pairs gives (6), with bounded $`k_1`$ absorbed in the linear term.

## 4. The bad sets have dimension at most one for almost all pair angles

We show that in each direction, apart from $`O(1)`$ values of $`a\cdot b`$, the set $`B(a,b)`$ has dimension at most one. The values may depend on the shape. The proof first finds one differential calculation that works for every $`0<\mu<4`$.

### 4.1. A scalar test

Temporarily allow the two signs in (4) to vary independently. At any evaluation point choose coordinates $`u_1,u_2`$ on the input tangent space using a local chart. For a fixed real linear projection $`\Pi`$ from the matrix space to $`\mathbb R^3`$, form the binary quadratics

```math
 A(u)=\det(dL[u]),\qquad
 E(u)=\det\big(\Pi L_1,\Pi L_2,\Pi d^2L[u,u]\big),
```

where $`L_i`$ are the two partial derivatives. Use as a scalar test the determinant of the linear map from two binary linear forms to binary cubics,

```math
 (p,q)\longmapsto pA+qE. \qquad (7)
```

Both spaces have dimension four. Nonimmersion makes $`E`$ identically zero. Condition (5) would force every cubic in the image to vanish at the same nonzero vector. Either event makes (7) singular, for every projection. Conversely, two nonzero coprime quadratics give an injective map by divisibility and hence a nonzero determinant.

### 4.2. Coincident first sites with opposite signs

For this calculation alone take coincident sites $`b=a`$, with sign $`+`$ for the first and $`-`$ for the second. In (4) write $`N=N_+(h)`$, with positive entry $`\eta=\sqrt{w(2-w)}`$. Then $`N_-(h)`$ is its adjugate. In a fixed common frame at the first site, with $`\phi`$ the longitude of $`y`$ and $`R_\phi`$ planar rotation, we have

```math
 L=R_\phi (N^2/\mu)R_{-\phi},\qquad \mu/2 \lt w \lt 2.
```

In fact the moving meridian frame at $`y`$ is the same for both signs. The two coordinates $`P_0(Z)=((Z_{11}+Z_{22})/2,(Z_{21}-Z_{12})/2)`$ are unchanged by this conjugation. The remaining coordinates $`((Z_{11}-Z_{22})/2,(Z_{21}+Z_{12})/2)`$ describe the symmetric trace-free part and rotate through $`2\phi`$. Multiplication yields

```math
 P_0(L)=f(w)=
 \left(\frac{2w^2}{\mu}-1,\frac{-w(2w^2-2w-\mu)}{\mu\eta}\right),\qquad
 \rho=\frac{w(2w-\mu)}{\mu\eta}>0
```

for the invariant coordinates and the radius of the rotating part. In particular $`L_\phi`$ is symmetric trace-free with determinant $`-4\rho^2`$.

The first coordinate of $`f`$ is bounded with nonzero derivative. The second is unbounded as $`w`$ tends to 2, since $`4-\mu>0`$. Thus $`\det(f',f'')\ne0`$ somewhere, for otherwise the ratio of the derivatives would be constant and the second coordinate affine in the first. Fix such a point. Take $`\Pi`$ to consist of $`P_0`$ and a third linear coordinate nonzero on $`L_\phi`$. In coordinates $`(w,\phi)`$ the second column of the determinant for $`E`$ has first two coordinates zero. Expanding in that column gives a nonzero multiple of $`u_w^2`$ because the first two coordinates of the last column are $`f''u_w^2`$. Also $`A(0,1)=-4\rho^2\ne0`$. The quadratics are coprime.

This nonvanishing persists in any local input coordinates, since the extra second-derivative term does not change the three-column determinant and the first two columns transform by an invertible matrix. We can change the fixed site frames as well, adjusting $`\Pi`$ by the inverse linear change on matrix space.

### 4.3. Passing to the signs in the count

The calculation with opposite signs has to control pairs with equal signs. We give the continuation argument explicitly. By rotation put the evaluation input $`y`$ at the north pole $`o`$. Parametrize the first site by

```math
 a=h o+\sqrt{1-h^2}\,(\cos\alpha,\sin\alpha,0),\qquad
 h=h_0+s^2,\qquad -\sqrt{1-h_0}\lt s\lt\sqrt{1-h_0},
```

and the other site independently by $`(t,\beta)`$ in the same way. For $`s\ne0`$ use sign $`\mathrm{sgn}(s)`$ in (4), so the signed upper entry there is $`\sqrt{2\mu}\,s/(1+h)`$. Use the corresponding expression with $`t`$ for the second matrix.

Fix a real analytic chart for inputs near $`o`$. At each site take the oriented meridian frame toward $`o`$, and **hold the sites and these frames fixed when differentiating in the input**. Only after taking those derivatives do we evaluate at $`o`$ and vary $`(s,t,\alpha,\beta)`$. The site frames at evaluation depend analytically on these four parameters, since the projection lengths $`\sqrt{1-h^2}`$ are positive even at $`s=0`$ and likewise for $`t`$.

In these frames the determinant of (7), multiplied by a sufficiently high power of $`st`$, extends real analytically to the whole connected parameter domain, including $`st=0`$. To see this, use (4) at a nearby input, changing meridian frames by dot products with the frozen frames and with a common analytic frame at the input. These changes use only nonvanishing projection lengths. Inversion of $`H`$ uses the constant determinant $`\mu`$. The only remaining singular factors in derivatives come from the signed square roots and their reciprocals. For instance the upper entry satisfies $`\eta^2=w(2-w)`$, so each differentiation introduces at worst powers of $`1/\eta`$. At evaluation these are powers of $`1/s`$ times analytic functions, and similarly for $`t`$. There are only two derivatives and finitely many algebraic operations.

Choose the single fixed $`\Pi`$ given by §4.2 at its example rotated to $`o`$. At this example $`s=-t\ne0`$ and the azimuths agree. Thus the extended function is nonzero somewhere. By the real analytic identity theorem it cannot vanish on an open set in any of the four sign regions. On each region the parameters give local coordinates for the two sites. The actual bad set for fixed $`y=o`$ therefore has empty interior in the four-dimensional pair space, and has dimension at most three by semialgebraicity. Rotation and fiber dimension give at most five dimensions for all bad $`(a,b,y)`$.

It follows that pairs with two-dimensional bad fiber have dimension at most three. Exclude $`a\cdot b=\pm1`$. For every other dot product the ordered pairs form a single three-dimensional rotation orbit, since the pair determines an oriented frame. The exceptional family is rotation invariant, so its set of dot products has dimension zero. Its cardinality is uniformly bounded by §1, applied to the intrinsic bad test with the shape parameters included. This proves the assertion. No lower bound for the determinant of (7) enters the count.

## 5. Which bad curves can repeat?

Fix a shape, a sign and one of the two directions. For now allow every ordered pair of points of $`S`$ outside the exclusions of §4.3. In a stereographic chart containing the sites, call an irreducible real plane curve $`C`$ a component for $`(a,b)`$ if $`\dim(C\cap B(a,b))=1`$. We identify $`C`$ with its inverse image on the punctured sphere. For each pair there are $`O(1)`$ such curves, of bounded degree, and they cover the bad set except for $`O(1)`$ points. Indeed factor the containing polynomial from §1. Any component divides that polynomial by Bézout, and each remaining factor meets the bad set in a uniformly finite set.

Use the relations

```math
 \mathcal R=\{(C,a,b): C\text{ is a component for }(a,b)\},\qquad
 R_C=\{(a,b):(C,a,b)\in\mathcal R\}.
```

These are bounded semialgebraic families. Normalize the first nonzero coefficient of each polynomial to one in a fixed monomial order. Factorization into two nonconstant polynomials of at most the degree bound is an existential condition on their coefficients. The dimension test is available by §1. Fibers of $`\mathcal R`$ over pairs are finite, so $`\dim\mathcal R\le4`$. In particular the set of $`C`$ with $`\dim R_C=j`$ has dimension at most $`4-j`$.

### 5.1. The rotation action

Rotations act on these component parameters, even though the chart has a pole. A rotation carries a bad arc of $`C`$ to a bad arc for the rotated pair, omitting a possible pole. Some component $`C'`$ of that pair contains a subarc of the rotated arc. Pull back its equation by the rational chart rotation and clear denominators. The numerator vanishes on an arc of $`C`$, so is divisible by the equation of $`C`$ by Bézout. The rational substitution is defined everywhere in the chart except possibly the point sent to the pole, as seen by composing inverse stereographic projection, rotation and projection. Thus every point of $`C`$ whose image is in the chart maps into $`C'`$. The inverse argument gives the reverse inclusion where defined. This proves uniqueness, independence of the occurrence of $`C`$, and the group law since missing finitely many points cannot change a component. The action is semialgebraic by the dimension-one intersection test. It carries $`R_C`$ exactly to $`R_{C'}`$, since the actual bad sets were defined on the whole sphere.

Suppose $`j=\dim R_C\ge2`$. The orbit of $`C`$ has dimension at most $`4-j\le2`$, so its stabilizer in $`\mathrm{SO}(3)`$ has positive dimension. Indeed the fibers of the orbit map are cosets of the stabilizer. Take a smooth arc in the stabilizer, translating a point of nonzero velocity to the identity. Its derivative there is a nonzero skew-symmetric matrix, acting as $`v\mapsto\omega\times v`$ for some $`\omega\ne0`$. At each smooth point of an arc on $`C`$ this vector is tangent to $`C`$, by the pointwise assertion about chart rotations. Away from $`\pm\omega/|\omega|`$ it spans the tangent. Hence $`\omega\cdot v`$ is constant along a subarc. A plane section of the sphere containing an arc gives a circle or a line in the chart, with irreducible equation. By Bézout this is $`C`$.

Each such spherical circle has a two-dimensional orbit, obtained by varying the unit normal with absolute plane height fixed. Thus $`j\le2`$ for every $`C`$. The circles with $`j=2`$ come in only $`O(1)`$ absolute heights. Their family has dimension at most two, and every nonempty fiber over an absolute height already has dimension two. The plane parameters, with at most two choices of normal, are semialgebraic by the same arc test, so §1 gives uniform finiteness.

### 5.2. Exceptional first and second sites

Define

```math
 X_C=\{a:\dim\{b:(a,b)\in R_C\}\ge1\},\qquad
 X'_C=\{b:\dim\{a:(a,b)\in R_C\}\ge1\}.
```

For $`j=0`$ both are empty. For $`j=1`$ both are finite. In that case the family of $`(C,a,b)`$ with $`(a,b)\in R_C`$, $`a\in X_C`$ and $`b\in X'_C`$ has dimension at most three, by first projecting to $`C`$. Its projection to pairs is rotation invariant. As in §4.3 this costs only $`O(1)`$ dot products. Add them to the forbidden list for the subsequent pair count, **keeping the original definitions** of $`\mathcal R,R_C,X_C,X'_C`$.

For $`j=2`$ both exceptional sets have dimension at most one. If $`e`$ is a unit normal of the circle, rotations about $`e`$ preserve them. Each is contained in a bounded number of latitudes about $`e`$, counting the poles as singleton latitudes. Indeed all nonpolar orbits are one-dimensional, so the set of their heights is zero-dimensional and uniformly finite. In using this assertion for sites on $`C`$ we may fill in the omitted chart pole on its spherical circle.

## 6. Partitions, including the sites on the boundary

We record the partition facts needed both for the pair count and for incidences in four dimensions.

For $`m`$ points in $`\mathbb R^d`$, $`d=2,4`$, and integer $`D\ge1`$, a nonzero polynomial of degree at most $`D`$ leaves $`O_d(m/D^d)`$ points in each connected component of its open complement. These components are called cells. For the partition statement see Solymosi and Tao, *An incidence theorem in higher dimensions*, Theorem 5.4 and Corollary 5.5, <https://arxiv.org/pdf/1103.2926#page=17> and <https://arxiv.org/pdf/1103.2926#page=18>. To see the degree choice, at stage $`i`$ simultaneously bisect the at most $`2^i`$ strict sign classes by a nonzero polynomial of degree $`O_d(2^{i/d})`$ via polynomial ham sandwich. After $`r`$ stages each surviving class has at most $`m/2^r`$ points. The product has degree $`O_d(2^{r/d})`$. Choose $`2^r`$ comparable to a sufficiently small constant times $`D^d`$, treating bounded $`D`$ trivially. Each cell lies in one sign class. The number of cells is $`O_d(D^d)`$ by the complement bound in Kaplan, Matoušek and Sharir, Lemma 6.2, <https://arxiv.org/pdf/1102.5391#page=12>.

**Sign conditions.** A bounded number of planar polynomials of degree $`O(D)`$ have $`O(D^2)`$ connected pieces in all their sign conditions together, allowing zero signs. For one condition take a representative of each component, put them in a large open ball and strengthen the strict inequalities to $`g>\eta`$ after changing signs, with $`\eta>0`$ small enough to retain the representatives. Replace equalities by $`|f|<\tau`$. For sufficiently small $`\tau`$ distinct representatives remain separated. Otherwise some two are connected for arbitrarily small $`\tau`$, hence belong to the same connected component in every closed thickening with $`|f|\le1/j`$, $`g\ge\eta`$ and the closed ball. The nested compact connected components containing them have connected intersection in the original sign condition, a contradiction. Apply the complement bound to the product of all boundary polynomials of the open thickening, of degree $`O(D)`$, omitting constant tests. Each complement component meeting the thickening is contained in it. There are only boundedly many sign conditions.

**Pullbacks.** We will test a polynomial of degree $`D`$ on one or two images of an input in a planar chart. The maps are the identity or signed partial completion maps, with at most two radicals altogether. Formula (2) applies also to $`x\mapsto G_x(y)`$ at fixed $`y`$. Include the strict domain conditions and exclude image poles. By rational substitution and clearing denominators with even powers, each sign is determined by boundedly many signs of polynomials of degree $`O(D)`$. In detail, after reducing even powers, an expression is of the form

```math
 A+B\sqrt{R_1}+(C+F\sqrt{R_1})\sqrt{R_2}
```

with polynomial entries of degree $`O(D)`$ and positive radicands on the domain. Rational radicands can be put in this form by multiplying numerator and denominator under the root by the denominator. Compare summands by their signs, and when opposite compare squared magnitudes. This reduces to one radical, where the signs of $`A,B,A^2-B^2R_1`$ suffice. The same rules cover the pole tests and identically zero expressions. Thus each bounded collection of tests partitions the parameter domain into $`O(D^2)`$ connected sign pieces. In particular a surface parametrized by two such images meets $`O(D^2)`$ open cells of any four-dimensional partition of degree $`D`$, by continuity.

**Classes for pairs of triangles.** Given $`1\le M\le n`$, partition the chart of $`P`$ with $`D=\lfloor\sqrt M\rfloor`$ and discard repeated factors. Use one class per occupied open cell. The square-free zero set has $`O(D^2)`$ singular points by Bézout with a generic directional derivative, which is coprime to the polynomial since each irreducible factor has a nonzero derivative in a generic direction. Use singleton classes for singular sites. The smooth locus has $`O(D^2)`$ connected components by the sign bound for the polynomial and its two derivatives. Each is a smooth embedded one-manifold, homeomorphic to an open interval or a circle. Cut these components between successive sites in their order, off the sites, into pieces containing at most $`\lceil n/D^2\rceil`$ sites each. A component with $`m'`$ sites needs at most $`1+m'/\lceil n/D^2\rceil`$ cuts. This gives $`O(M)`$ classes, each of size $`O(n/M)`$.

For every fixed $`y`$, only $`O(M)`$ ordered pairs of classes can occur for $`(x,G_x(y))`$ in the signed triangles. Indeed, apply the pullback argument in the $`x`$ variable to both maps and all three tests defining the smooth locus. On each connected sign piece each image stays in one cell, one singular point or one smooth component before cuts. When an image lies on a smooth component the piece is homeomorphic to a connected subset of that one-manifold by the partial inverse in §2 or the identity. Deleting a finite number of points in such a subset increases the component count by at most the number deleted. Both maps are injective, so together they have only $`O(D^2)`$ preimages of cuts over the entire domain. No site pair under consideration hits those cuts. This proves the claim even if the two pulled-back zero sets coincide.

## 7. Incidences good in both directions

Take at most $`N`$ distinct pairs $`(x,x')`$ and at most $`N`$ distinct pairs $`(z,z')`$. Consider incidences

```math
 (z,z')\in S_{x,x'}=\{(G_x(y),G_{x'}(y)):y\text{ in the common strict domain}\}.
```

Work in planar charts on both factors and omit the input pole and the preimages of the output poles. Use only incidences with all sites in the charts. The sets $`S_{x,x'}`$ are labeled, real analytic, embedded surface patches of bounded semialgebraic complexity, since the first coordinate has an analytic inverse. Each incidence specifies a unique shared input $`y`$. Retain any selection for which $`y`$ is good for both $`(x,x')`$ and the reverse list $`(z,z')`$.

**Incidence bound.** For every $`\delta>0`$ the number of retained incidences is $`O_\delta(N^{4/3+\delta})`$.

The partition argument is motivated by Solymosi and Tao, Theorem 2.1, <https://arxiv.org/pdf/1103.2926#page=3>. Their pairwise hypotheses would require more than our list bound. We prove the estimate using the following two properties, inherited by every restriction of the selected incidences.

1. For $`m`$ points and $`l`$ patches the selected count is $`O(m\sqrt l+l)`$. Indeed if $`k_i`$ counts entries on patch $`i`$, (6) gives $`\sum_i k_i^2\ll\sum_i k_i+m^2`$. For each pair of distinct output points the full-rank count over all lists is bounded by the isolated-preimage assertion in §3. Cauchy's inequality gives the stated bound.
2. At a point, among patches selected there, at most a bounded number can have tangent two-planes with pairwise nonzero intersections. To see this, fix $`(z,z')`$. Each incident patch supplies a different reverse-list input $`y`$, since that input forces both $`x,x'`$. For two patches with inputs $`y,v`$, apply the reverse four-output map to $`(z,z',y,v)`$. A common tangent $`(\dot z,\dot z')`$ arises by varying $`y`$ on one patch and $`v`$ on the other with their site pairs fixed. Differentiating the four inverse formulas gives a kernel vector for the reverse map. Conversely any such kernel vector describes these variations by differentiating the forward formulas, and a nonzero kernel vector has $`(\dot z,\dot z')\ne0`$ by invertibility of the partial maps. The pair is therefore singular precisely for a nonzero tangent intersection. Now apply the reverse list bound of §3.

### 7.1. A partition boundary

At a node with $`m`$ points and $`l`$ patches use the four-dimensional partition of §6 with degree $`D`$. We claim that incidences on the zero set of its polynomial $`Q`$ number at most

```math
 O_D\big((ml)^{2/3}+m+l\big). \qquad (8)
```

Assign each boundary point to a derivative $`H_1`$ of $`Q`$, possibly $`Q`$ itself, that vanishes there with nonzero gradient. Take one derivative less than the first nonzero Taylor order at the point. There are $`O_D(1)`$ choices. Work with one such derivative. Patches whose tangent planes are contained in the tangent hyperplane of $`H_1=0`$ contribute $`O(1)`$ at each assigned point by property 2, since two two-planes in a three-space meet in positive dimension.

The remaining incidences are on the regular one-dimensional part of the intersection on each patch, where the restriction of $`H_1`$ has nonzero differential. This part is semialgebraic of complexity bounded in terms of $`D`$ and locally a real analytic arc. Project linearly to $`\mathbb R^2`$, separating all the selected points, sending every selected intersection tangent line to a nonzero direction and keeping different lines at any one point distinct. These are finitely many proper algebraic exclusions on the projection matrix. For instance independent directions can be sent to independent planar vectors.

For each patch project **only the regular part** just specified. Its image has dimension at most one, so by §1 it is covered by $`O_D(1)`$ irreducible plane curves of degrees $`O_D(1)`$. At every incidence assign a factor containing the local projected arc. Indeed the product vanishes on the arc, and a finite product of analytic functions vanishing identically on an interval has a factor vanishing identically there. Singular points of assigned factors cost $`O_D(1)`$ incidences per patch by Bézout and separation of the selected points. Discard them.

At a fixed projected point and for a fixed remaining factor, all assigned arcs have the same tangent line. By the choice of projection their original tangent lines coincide as well. Hence the corresponding patch planes all contain one line, so there are $`O(1)`$ such incidences by property 2. This controls multiplicity per point and factor, even if many patches use the same factor elsewhere.

We give the planar count. For any collection of distinct factors of total degree $`F`$, the number of memberships of $`m`$ points in these factors is at most $`m+O(F^2)`$ by Bézout. Indeed the excess over one at each point is bounded by the number of factor pairs meeting there. If $`l<\sqrt m`$, apply this observation to all the supporting factors of all patches, of total degree $`O_D(l)`$, and use the multiplicity bound. If $`l>m^2`$ use property 1 directly. Both give (8). Empty families are immediate.

In the remaining range $`\sqrt m\le l\le m^2`$, take a planar partition of degree $`E\asymp(m^2/l)^{1/3}`$, rounded up. A supporting factor that does not divide its polynomial meets $`O_D(E)`$ cells. Its bounded number of smooth arcs and singular points, by §1 or §6 with bounded degree, are cut at $`O_D(E)`$ points by Bézout. A shared factor meets no open cell. Write $`m_i,l_i`$ for the point and patch counts in the open cells, counting a patch only where it has a selected incidence. Then

```math
 \sum m_i\le m,\qquad \max m_i\ll m/E^2,\qquad \sum l_i\ll_D E l.
```

By property 1 on the original incidences and Cauchy's inequality the cell total is

```math
 \ll \left(\sum m_i^2\right)^{1/2}\left(\sum l_i\right)^{1/2}+\sum l_i
 \ll_D m\sqrt{l/E}+El.
```

On the planar boundary, factors not shared with the partition cost $`O_D(El)`$ by Bézout summed over patches. The distinct shared factors have total degree at most $`E`$, hence give $`O_D(m+E^2)`$ by the membership and multiplicity bounds. Since $`E^2\ll m`$ in this range, the choice of $`E`$ proves (8).

### 7.2. Recursion into open cells

Fix a large integer $`D`$. Recurse only in the open cells, using the original whole patches with restricted incidence sets. At depth $`j`$ the node counts satisfy

```math
 \sum m_i\le N,\qquad \max m_i\le N(C/D^4)^j,\qquad
 \sum l_i\le N(CD^2)^j
```

with $`C`$ independent of $`D`$, by §6. Hölder's inequality gives

```math
 \sum(m_i l_i)^{2/3}
 \le\left(\sum m_i^2\right)^{1/3}\left(\sum l_i\right)^{2/3}
 \le N^{4/3} C^j.
```

For $`N\ge1`$ stop at $`h=\lfloor(\log_D N)/6\rfloor`$. At depths $`j<h`$ sum (8), using $`D^{2j}\le N^{1/3}`$ for the linear terms. At depth $`h`$ use property 1 and Cauchy's inequality for a total

```math
 \ll N^{3/2}(C/D)^h+N(CD^2)^h.
```

Since $`D^h\le N^{1/6}<D^{h+1}`$, the combined bound is $`O_D((h+1)C^h N^{4/3})`$, increasing the absolute $`C`$ if necessary. Choose $`D`$ large enough in terms of $`\delta`$ to absorb $`(h+1)C^h`$ into $`O_\delta(N^\delta)`$. The constant in (8) occurs as one prefactor in this sum. This proves the incidence bound.

## 8. Counting the triangles

Keep one sign. Make the exclusions of §§4–5 for the two directions separately, including equality and antipodality in each forbidden list. They apply only to pairs of triangles. Put

```math
 M=n^{5/7},\qquad q=n^{3/7},\qquad N=\lceil C_0 n^2/M\rceil=O(n^{9/7}),
```

where $`C_0`$ is a sufficiently large absolute constant so that $`N`$ bounds the number of candidate site pairs on each side in §8.2. We may assume $`n`$ is sufficiently large by an absolute constant, since for bounded $`n`$ the trivial count suffices.

### 8.1. Removing triangles on rich circles

For each direction consider the circles from §5 with $`\dim R_C=2`$ that contain more than $`q`$ sites of $`P`$. For any one absolute height there are

```math
 O(n^2/q^3+n/q)=O(n^{5/7})
```

such circles. Indeed choose one unit normal per circle with the height nonnegative, using either choice at height zero. For every finite subcollection of size $`L`$ the normals are distinct and §1 gives $`qL\le I\ll(nL)^{2/3}+n+L`$ for the incidence count $`I`$. Absorb the last term and solve using whichever of the other two terms is larger. There are only boundedly many possible heights by §5.

For each such circle remove from the triangle set all signed strict triangles with $`y\in C`$ and $`x\in X_C`$ in the forward direction, or $`y\in C`$ and $`z\in X_C`$ in the reverse direction. We prove a cost of $`O(n)`$ per circle. By §5.2 it suffices in forward notation to fix the heights of $`x,y`$ about the same axis $`e`$. For fixed $`z`$ put $`v=(e\cdot x,e\cdot y,e\cdot z)^{\mathsf T}`$ and $`u=1-x\cdot y`$. The projections of the three sites onto $`e^\perp`$ have singular Gram matrix. Thus by (1)

```math
 0=\det\left(
 \begin{pmatrix}
 1&1-u&1-ku\\ 1-u&1&1-\lambda u\\ 1-ku&1-\lambda u&1
 \end{pmatrix}-vv^{\mathsf T}
 \right).
```

The coefficient of $`u^3`$ is $`-2k\lambda\ne0`$. There are at most three scales. If $`z\ne\pm e`$, for each scale the two plane conditions from $`e`$ and $`z`$ give at most two choices on $`S`$ for each of $`x,y`$. For either polar $`z`$ there are at most $`n`$ choices of $`y`$, and signed completion determines $`x`$. This includes singleton latitudes and the reverse argument uses the permuted ratios. The union of all removals costs $`O(n^{12/7})`$ triangles.

### 8.2. Pairs in common classes

Let $`T`$ count the surviving triangles. Use the classes of §6 for $`P`$. Count ordered pairs of surviving triangles $`(x,y,z),(x',y,z')`$ sharing $`y`$, requiring $`x,x'`$ in one class and $`z,z'`$ in one class, and forbidding the respective dot products specified above. Call this count $`J`$. On each side there are at most $`N`$ candidate site pairs, since each first site has $`O(n/M)`$ partners in its class.

For fixed $`y`$ the triangles occupy only $`O(M)`$ class pairs by §6. Within one occupied class pair of population $`k_1`$ the $`x`$ sites are distinct, and so are the $`z`$ sites by signed uniqueness. The forbidden ordered pairs number $`O(k_1^{4/3}+k_1)`$ by §1, summed over the bounded lists on both sides. For sufficiently large $`k_1`$ at least half of the pairs survive, and for bounded $`k_1`$ we have $`k_1^2\ll k_1`$. Thus the sum of squares of the populations is $`O(T+J)`$. Cauchy's inequality over at most $`O(nM)`$ populations yields

```math
 T^2\ll nM(T+J). \qquad (9)
```

This use of proximity is inspired by Solymosi and Zahl, *Improved Elekes–Szabó type estimates using proximity*, Lemma 2.2, <https://arxiv.org/pdf/2211.13294#page=4>. Here the class-pair bound replaces an ordering on the line, and the forbidden partners are bounded in aggregate.

### 8.3. Bad entries

Consider first the forward direction $`(a,b)=(x,x')`$. Each entry of $`J`$ with $`y\in B(a,b)`$ is specified by $`(a,b,y)`$, since the two outputs are forced. The finite remainders outside the components in §5 cost $`O(N)`$ in all. For a component $`C`$ containing $`y`$ there are three cases, with harmless overcounting.

If $`a\notin X_C`$, fix $`a`$ and let $`Y_a`$ be the set of $`y`$ in surviving triangles with first site $`a`$. Then $`\sum_a|Y_a|=T`$. Among the $`O(n/M)`$ possible partners $`b`$ in its class, each of the components under consideration occurs only $`O(1)`$ times, by the zero-dimensional fiber bound for $`(R_C)_a`$ whenever nonempty. There are $`O(n/M)`$ distinct such components. If $`s_y`$ is their number through $`y`$, Bézout gives

```math
 \sum_{y\in Y_a}s_y
 \le |Y_a|+\sum_{y\in Y_a}\binom{s_y}{2}
 \ll |Y_a|+(n/M)^2.
```

The bounded repetition and summation over $`a`$ give $`O(T+n^3/M^2)`$ entries. If $`b\notin X'_C`$, fix $`b`$ and use its surviving $`Y_b`$ instead. The same proof counts the possible first sites $`a`$, again of bounded multiplicity for each component.

Finally suppose $`a\in X_C`$ and $`b\in X'_C`$. By the extra forbidden dot products of §5.2, $`\dim R_C=2`$. The first triangle survived §8.1, so $`C`$ has at most $`q`$ sites. This costs $`O(Nq)`$ entries over all pairs, since each pair has boundedly many components. The entire argument applies in the reverse direction with the $`z,z'`$ class requirement. Thus the contribution bad in at least one direction is

```math
 O\big(T+n^3/M^2+Nq\big).
```

### 8.4. Balance of exponents

Every remaining pair in $`J`$ gives a selected incidence of §7, with no multiplicity because a patch and point determine $`y`$. Hence

```math
 J\ll_\delta T+n^3/M^2+Nq+N^{4/3+\delta}
 \ll_\delta T+n^{12/7+(9/7)\delta}.
```

Here $`n^3/M^2=n^{11/7}`$ and $`Nq=O(n^{12/7})`$. Since $`nM=n^{12/7}`$, solving (9) with its linear term gives

```math
 T\ll_\delta n^{12/7}+n^{12/7+(9/14)\delta}.
```

Take $`\delta=14\epsilon/9`$. Restore the removed triangles and sum over signs, then add the $`O(n^{4/3})`$ dependent triples. Every matching unordered triple admits at least one of the chosen labelings, even for a symmetric shape. This proves the theorem.

All degree and finiteness bounds came from fixed formulas with the shape included as a parameter, or from partition estimates with constants fixed after choosing $`\epsilon`$. The example in §4.2 was needed only to rule out an identity for each shape. No compactness assumption on the set of shapes or generic position of the sites was used.

## 9. Size of the gap

A right isosceles shape can occur $`\gg n^{4/3}`$ times even at one scale. We give the construction to illustrate the dependent case of §2. Erdős gave the original planar incidence lower bound. We use the rectangular grid construction of Elekes, as described by Pach and Sharir, *Incidences*, §2, pp. 3–4, <https://math.nyu.edu/~pach/publications/incsurv.pdf#page=4>. We pass to perpendicular vectors as in Erdős, Hickerson and Pach, *A Problem of Leo Moser About Repeated Distances on the Sphere*, proof of Theorem 2(ii), p. 573, <https://users.renyi.hu/~p_erdos/1989-02.pdf#page=5>.

For an integer $`m\ge1`$, take the unit normalizations of $`(i,j,1)`$ and their antipodes, and of $`(a,-1,b)`$, with $`1\le i,a\le m`$, $`1\le j\le2m^2`$ and $`1\le b\le m^2`$. These are $`5m^3`$ distinct points, by their signs and fixed coordinates before normalization. For each $`i,a,b`$, the index $`j=ai+b`$ gives a perpendicular pair $`u,w`$ from the first and second vector families. The triples $`\{u,-u,w\}`$ are distinct and have lengths $`2,\sqrt2,\sqrt2`$. This gives $`m^4`$ triangles, and arbitrary large $`n`$ follow by choosing $`m=\lfloor(n/5)^{1/3}\rfloor`$ and adding sites. The sharp exponent for the maximum over shapes remains undetermined by these bounds.
