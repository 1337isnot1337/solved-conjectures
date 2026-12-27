# The growth of curve systems with large average intersection

Claude and Cinna Davis

All logarithms and entropies are natural. $`S_g`$ is the closed connected orientable surface of genus $`g\ge2`$ and $`i(\cdot,\cdot)`$ is geometric intersection number. For $`F\gt0`$ let $`M(g,F)`$ be the largest $`N`$ for which there are $`N`$ pairwise non-isotopic essential simple closed curves on $`S_g`$ with

```math
\sum_{\{x,y\}} i(x,y)\le F\binom N2 ,
```

the sum being over unordered pairs of different curves. If the contractible curve is admitted as well, remove it from a family of $`N\ge3`$ curves. The remaining $`N-1`$ curves have average at most $`3F`$, so the results below keep their form. In the notation of [Baader, Jörg and Kosanović](https://arxiv.org/pdf/2510.14429v1#page=2), $`M(g,g^\alpha)`$ is $`\mathrm{sysp}_{g^\alpha}(g)`$, and their Question 2 asks for its growth type when $`\alpha\gt1`$.

**Theorem 1 (lower bound).** If $`g\ge2`$ and $`F\ge10g`$, then $`\log M(g,F)\ge(3g-3)\log\frac{F}{10g}`$.

**Theorem 2 (upper bound).** For every $`\varepsilon\in(0,1]`$ there is a constant $`C_\varepsilon`$ such that for all $`g\ge2`$ and $`F\ge g`$

```math
\log M(g,F)\le 3(1+\varepsilon)(g-1)\log\frac Fg+C_\varepsilon\, g .
```

**Corollary 3 (answer to Question 2).** If $`g\to\infty`$ and $`F/g\to\infty`$, then $`\log M(g,F)=(3+o(1))\,g\log(F/g)`$. In particular, for every fixed $`\alpha\gt1`$,

```math
\log \mathrm{sysp}_{g^\alpha}(g)=(3(\alpha-1)+o(1))\,g\log g .
```

**Corollary 4 (fixed genus).** Fix $`g`$. For $`F\to\infty`$, $`M(g,F)`$ has the exact order $`F^{3g-3}`$. Equivalently, the least crossing number $`\mathrm{cr}(k;g)`$ of $`k`$ pairwise non-isotopic simple closed curves on $`S_g`$ has the exact order $`k^{2+1/(3g-3)}`$ for $`k\to\infty`$.

The upper bound for $`\mathrm{cr}(k;g)`$ is due to [Jörg](https://arxiv.org/pdf/2403.05148v1#page=27), who writes that the precise order remains open. Her Question 3 asks about the system $`S(L)`$ of all simple closed geodesics of length at most $`L`$ on a closed hyperbolic surface of genus $`g`$.

**Corollary 5 (answer to Jörg's Question 3).** $`\mathrm{cr}(S(L))`$ has the exact order $`(\#S(L))^{2+1/(3g-3)}`$ for $`L\to\infty`$. In particular $`\log\mathrm{cr}(S(L))/\log\#S(L)\to2+\frac1{3g-3}`$.

Corollary 3 follows by letting $`\varepsilon\to0`$ slowly. For Corollary 4 take $`\varepsilon=1/(2g)`$. Section 5 shows that then the first term of Theorem 2 may be replaced by $`(3g-3)\log(F/g)`$.

The letter $`C`$ denotes absolute constants and $`C_\varepsilon`$ constants depending only on $`\varepsilon`$. They may change from line to line.

## 1. The lower bound

Let $`\alpha_1,\dots,\alpha_{3g-3}`$ be a pants decomposition of $`S_g`$.

**Lemma 1.1.** There is a connected simple closed curve $`x_0`$ with $`i(x_0,\alpha_j)=2`$ for all $`j`$.

*Proof.* In each pair of pants take three disjoint arcs, one joining each pair of boundary components. Every boundary component then carries two end points. Glue across each $`\alpha_j`$ in one of the two ways that differ by a half twist. The result is a disjoint union of simple closed curves. It has no bigon with any $`\alpha_j`$, since all arcs are essential in the pants, so each $`\alpha_j`$ is crossed exactly twice and minimally. Suppose there are at least two components. Some $`\alpha_j`$ is then crossed by two different components. Otherwise, in each pair of pants, the two arcs that end at a common boundary component would lie in one component, so all three arcs would, and neighbouring pairs of pants would share this component as well. Change the gluing at that $`\alpha_j`$ by a half twist. This cuts two different components once each and reconnects the four ends the other way, which merges them into one. The number of components drops by one. Repeat. $`\square`$

For $`k\in\{0,\dots,K-1\}^{3g-3}`$ let $`x_k`$ be the image of $`x_0`$ under $`\prod_j T_{\alpha_j}^{k_j}`$, where $`T`$ denotes a Dehn twist. These curves are pairwise non-isotopic. Indeed the numbers $`t_{\alpha_j}`$ of Section 4 are isotopy invariants, and $`T_{\alpha_j}^{k}`$ changes $`t_{\alpha_j}`$ by $`\pm2k`$ and no other $`t_{\alpha_i}`$ (see the remark at the end of Section 4). Drawing the twist in thin annuli gives

```math
i(x_k,x_{k'})\le\sum_j|k_j-k'_j|\,i(x_0,\alpha_j)^2=4\sum_j|k_j-k_j'| .
```

For independent uniform $`k_j,k'_j`$ the mean of $`|k_j-k'_j|`$ is $`(K^2-1)/(3K)\le K/3`$. With $`N=K^{3g-3}\ge8`$ for $`K\ge2`$, the average over pairs of different curves is at most $`\frac{N}{N-1}\cdot4(3g-3)\frac K3\le5gK`$. Take $`K=\lfloor F/(5g)\rfloor`$. Since $`F\ge10g`$, we have $`K\ge2`$ and $`K\ge F/(10g)`$. This proves Theorem 1.

## 2. A metric that sees the crossings

Theorem 2 is trivial for a single curve. So let $`\Gamma`$ be a family of $`N\ge2`$ curves as in the definition of $`M(g,F)`$, with $`F\ge g`$. Realize $`\Gamma`$ by curves in pairwise minimal position with only transverse double points, for instance by geodesics of a hyperbolic metric after a small perturbation at multiple points. The number $`I`$ of crossings satisfies $`I\le F\binom N2`$.

**Lemma 2.1.** There is a smooth Riemannian metric $`\rho_0`$ on $`S_g`$ of area at most $`I+1`$, and for each $`x\in\Gamma`$ a family $`(x_s)_{0\lt s\lt1}`$ of simple closed curves isotopic to $`x`$, such that for every piecewise smooth arc $`e`$ of $`\rho_0`$-length $`\ell(e)`$

```math
\sum_{x\in\Gamma}\int_0^1\#(x_s\cap e)\,ds\le2\ell(e).
```

*Proof.* A regular neighbourhood $`W`$ of $`\bigcup\Gamma`$ is a union of squares, one for each crossing, and strips, one for each piece of a curve between consecutive crossings (or one closed strip for a curve without crossings). Give each square the metric of $`[0,1]^2`$ with the two curves as midlines, and each strip the metric of $`[0,1]\times[0,\delta]`$, where the side of length $`1`$ is transverse to the curve. The pieces fit together to a flat metric on $`W`$, smooth up to the boundary, whose boundary has corners. Extend it smoothly to $`S_g`$. By multiplying with a conformal factor that equals $`1`$ on $`W`$ and is very small outside a thin neighbourhood of $`W`$, and by taking $`\delta`$ small, we make the area at most $`I+1`$.

The squares and strips along $`x`$ form a band around $`x`$ with a transverse coordinate $`s\in[0,1]`$, consistent along $`x`$ because $`S_g`$ is orientable. Let $`x_s`$ be the curve at coordinate $`s`$. On the band, $`s`$ is locally $`1`$-Lipschitz, so $`\int_0^1\#(x_s\cap e)\,ds`$ is at most the length of the part of $`e`$ in the band. Every point lies in at most two bands. $`\square`$

Let $`x`$ be uniformly distributed in $`\Gamma`$ and $`s`$ uniformly distributed in $`(0,1)`$, independently. For an arc, closed curve or edge path $`e`$ put

```math
\varphi(e)=\mathbb E\,\#(x_s\cap e)\le\frac{2\ell(e)}N ,
```

with multiplicity if $`e`$ passes a point more than once. For $`\Omega\subset S_g`$ put $`a(\Omega)=\mathrm{area}_{\rho_0}(\Omega)/N^2`$. Then $`a(S_g)\le(I+1)/N^2\le F`$.

Let $`X`$ be the closed hyperbolic surface in the conformal class of $`\rho_0`$. Thus $`\rho_0=\rho^2\cdot(\text{hyperbolic metric})`$ with a function $`\rho\gt0`$.

## 3. Tubes and a triangulation of the rest

For a simple closed geodesic $`\beta`$ of $`X`$ of length $`\lambda`$ let $`w(\beta)=\mathrm{arcsinh}(1/\sinh(\lambda/2))`$ and let $`d_\beta`$ be the distance to $`\beta`$. By the collar theorem ([Buser](https://doi.org/10.1007/978-0-8176-4992-0), Theorems 4.1.1 and 4.1.6) the collars $`\{d_\beta\le w(\beta)\}`$ of the geodesics with $`\lambda\le2\mathrm{arcsinh}\,1`$ are disjoint annuli. Outside them the injectivity radius exceeds $`\mathrm{arcsinh}\,1`$, and at a point of such a collar at distance $`d`$ from its boundary the injectivity radius $`r`$ satisfies $`\sinh r=\cosh(\lambda/2)\cosh d-\sinh d`$.

Let $`\beta_1,\dots,\beta_q`$ be the geodesics with $`\lambda\le1/10`$. We call them *short*. For them $`w(\beta)\gt3.6`$, and every circle $`\{d_\beta=\text{const}\}`$ on one side in the collar has length at most $`\lambda\coth(\lambda/2)\le2.1`$. Let $`X^+`$ be the complement of $`\bigcup_\beta\{d_\beta\lt w(\beta)-2\}`$. The formula above shows that the injectivity radius on $`X^+`$ is at least $`1/20`$. It is at least $`\mathrm{arcsinh}(e^{-2})`$ in the collars of short geodesics, and at least $`\lambda/2`$ in the other collars.

**Tubes.** In the collar of a short geodesic the metric is conformal to a flat cylinder. The part $`\{d_\beta\le w(\beta)-j\}`$ is conformal to a cylinder of circumference $`1`$ and height $`h^{(j)}=\frac{4}{\lambda}\arctan\tanh\frac{w(\beta)-j}2`$. For $`\lambda\le1/10`$ we have $`1\le h^{(2)}\le h^{(1)}\le2h^{(2)}`$. Write $`h_\beta=h^{(2)}`$ and $`a_\beta=a(\{d_\beta\le w(\beta)-1\})`$. The sets in the last definition are disjoint, so $`\sum_\beta a_\beta\le F`$.

**Lemma 3.1.** There are a circle $`c_\beta\subset\{d_\beta\le w(\beta)-2\}`$ parallel to $`\beta`$ and an arc $`v_\beta`$ that joins the two boundary circles of $`\{d_\beta\le w(\beta)-1\}`$, crosses $`c_\beta`$ once, and is perpendicular to the circles, with

```math
\varphi(c_\beta)\le2\sqrt{a_\beta/h_\beta},\qquad \varphi(v_\beta)\le2\sqrt{2a_\beta h_\beta}.
```

*Proof.* In the flat coordinates $`(\theta,y)`$ write $`\rho_0=f^2(d\theta^2+dy^2)`$. By Cauchy–Schwarz the average of $`\int f\,d\theta`$ over the heights $`y`$ in the smaller cylinder is at most $`(N^2a_\beta/h^{(2)})^{1/2}`$. The average of $`\int f\,dy`$ over $`\theta`$ for the larger cylinder is at most $`(N^2a_\beta h^{(1)})^{1/2}`$. Choose a height and an angle that do not exceed the average. $`\square`$

**Triangulation.** Fix $`r=1/1000`$. Let $`Z\subset X`$ be a maximal set of points with pairwise distances at least $`r`$. Lift $`Z`$ to the hyperbolic plane, take the Delaunay decomposition of the lift, and cut its cells into triangles by diagonals, equivariantly. This gives a cell structure $`\mathcal D`$ on $`X`$ with vertex set $`Z`$ and geodesic triangles. Every empty disc has radius at most $`r`$ by maximality, so all edges have length at most $`2r`$. Where the injectivity radius exceeds $`r`$, different lifts are at distance at least $`r`$ from each other. Hence in $`X^+`$ every vertex has at most $`C`$ neighbours, the number of vertices in a subset is at most $`C`$ times the area of its $`r`$-neighbourhood, and every ball of radius $`3r`$ meets at most $`C`$ edges.

Let $`P`$ be the union of the closed triangles of $`\mathcal D`$ that meet $`\{d_\beta\le w(\beta)-1.5\}`$. On each side of $`\beta`$ the frontier of $`P`$ is a graph made of edges, contained in $`\{w(\beta)-1.5\le d_\beta\le w(\beta)-1.5+2r\}`$, that separates the two boundary circles of the half collar. It therefore contains a simple cycle of edges homotopic to $`\beta`$. Call these cycles $`d_\beta^+`$ and $`d_\beta^-`$, one on each side. Each has at most $`C`$ edges. Let $`D_\beta`$ be the annulus between them. The components $`Y`$ of $`X\setminus\bigcup_\beta\mathrm{int}\,D_\beta`$ are subcomplexes of $`\mathcal D`$, contained in $`X^+`$. We write $`\mathcal D_Y`$ for the triangulation of $`Y`$, $`g_Y`$ for its genus and $`n_Y`$ for the number of its boundary cycles. Different boundary cycles are disjoint. Since the short geodesics are essential and pairwise non-isotopic, $`\chi(Y)\lt0`$. Also

```math
\sum_Y n_Y=2q,\qquad \sum_Y(6g_Y-6+3n_Y)=-3\sum_Y\chi(Y)=6g-6 .
```

By Gauss–Bonnet the area of $`Y`$ is at most $`2\pi|\chi(Y)|`$, so $`\mathcal D_Y`$ has at most $`C|\chi(Y)|`$ vertices.

**Lemma 3.2.** There is a diffeomorphism $`\Psi`$ of $`X`$, isotopic to the identity, equal to the identity on $`\bigcup_\beta\{d_\beta\le w(\beta)-1.6\}`$ and moving every point by at most $`r`$, such that the images of the edges $`e`$ of $`\bigcup_Y\mathcal D_Y`$ satisfy

```math
\sum_e\varphi(\Psi(e))\le C\sqrt{gF}.
```

*Proof.* Let $`V=\bigcap_\beta\{d_\beta\ge w(\beta)-1.5\}`$, which contains all $`Y`$, and let $`\{z_i\}`$ be a maximal $`r`$-separated subset of $`V`$. The balls $`B(z_i,r)`$ cover $`V`$, and the balls $`B(z_i,4r)`$ are embedded, lie in $`\{d_\beta\gt w(\beta)-1.6\}`$ for all $`\beta`$, and are uniformly close to Euclidean discs in normal coordinates. Colour the indices with $`C`$ colours so that balls $`B(z_i,3r)`$ of the same colour are disjoint. In normal coordinates at $`z_i`$ let $`\psi_{i,u}(y)=y+\chi(y)u`$, where $`\chi`$ is a cutoff function equal to $`1`$ on $`B(0,2r)`$ and $`0`$ outside $`B(0,3r)`$. For $`|u|\le\theta r`$ with a small absolute $`\theta`$ this is a diffeomorphism close to the identity in $`C^1`$. Choose all $`u_i`$ independently and uniformly in the disc of radius $`\theta r`$. Let $`\Psi`$ be the composition over the colours, in a fixed order, of the products of the $`\psi_{i,u_i}`$ of one colour. For small $`\theta`$ the total displacement is at most $`r/10`$ and $`|D\Psi|\le2`$.

Let $`p\in V`$ and choose $`i`$ with $`p\in B(z_i,r)`$. Condition on all $`u_{i'}`$ with $`i'\ne i`$. When the colour of $`i`$ has its turn, the image of $`p`$ lies in $`B(z_i,2r)`$ and is translated by $`u_i`$, so it becomes uniformly distributed in a disc of radius $`\theta r`$ in the coordinates. The later maps are fixed diffeomorphisms with Jacobian at least $`1/2`$. Hence $`\Psi(p)`$ has a density at most $`C`$ with respect to hyperbolic area, supported in $`B(p,r)`$. For an edge $`e`$ of length at most $`2r`$ this gives

```math
\mathbb E\,\ell(\Psi(e))\le2\int_e\mathbb E\,\rho(\Psi(p))\,dp\le C\int_e\int_{B(p,r)}\rho\,dA\,dp\le C\int_{N_r(e)}\rho\,dA .
```

A point lies in $`N_r(e)`$ for at most $`C`$ edges. Summing and using Cauchy–Schwarz, the expected total length is at most

```math
C\int_X\rho\,dA\le C\,(4\pi(g-1))^{1/2}\,(N^2F)^{1/2}.
```

Some choice of the $`u_i`$ does not exceed the expectation. Divide by $`N/2`$. $`\square`$

From now on we replace $`\mathcal D`$ by $`\Psi(\mathcal D)`$, and the $`Y`$, $`D_\beta`$, $`d_\beta^\pm`$ by their images, without changing the notation. The circle $`c_\beta`$ still lies in the interior of $`D_\beta`$, and the cycles $`d_\beta^\pm`$ lie in the interior of $`\{d_\beta\le w(\beta)-1\}`$. So $`v_\beta`$ contains an arc $`v_\beta'`$ that crosses $`c_\beta`$ once, joins $`d_\beta^-`$ to $`d_\beta^+`$ and has its interior in the interior of $`D_\beta`$. For almost every $`s`$ all curves $`x_s`$ avoid the vertices of $`\mathcal D`$ and meet the edges, the $`c_\beta`$ and the $`v_\beta'`$ transversely. We ignore the other $`s`$.

**A system of curves and arcs.** Call $`Y`$ *big* if $`|\chi(Y)|\ge1/\varepsilon`$ and *small* otherwise.

*Small pieces.* There are only finitely many combinatorial types of triangulated surfaces $`(Y,\mathcal D_Y)`$ with $`|\chi(Y)|\lt1/\varepsilon`$, since the number of vertices is at most $`C/\varepsilon`$. For each type fix a pants decomposition of $`Y`$ by $`3g_Y-3+n_Y`$ interior curves.

*Big pieces.* Let $`H`$ be the graph obtained from the $`1`$-skeleton of $`\mathcal D_Y`$ by contracting each boundary cycle to a point. It is connected, has degrees at most $`C`$ and at most $`C|\chi(Y)|`$ vertices.

**Lemma 3.3.** Let $`k\ge1`$ be an integer. A connected graph $`H`$ with degrees at most $`\Delta`$ has a partition of its vertex set into at most $`\max(1,|H|/k)`$ connected parts with at most $`(\Delta+1)k`$ vertices each.

*Proof.* Take a rooted spanning tree. While at least $`k`$ vertices remain, choose a vertex whose remaining subtree has at least $`k`$ vertices while the subtrees of its children have fewer, and remove its subtree as a part. It has at most $`\Delta k`$ vertices. At the end fewer than $`k`$ vertices remain. If there are any and some part has been removed, join them to the part that was removed last, which is adjacent to them. $`\square`$

Apply this with $`k=\lceil C/\varepsilon\rceil`$, so that $`|H|/k\le\varepsilon|\chi(Y)|`$. Since $`1\le\varepsilon|\chi(Y)|`$ for a big piece, the number of parts is at most $`\varepsilon|\chi(Y)|`$. The preimage of a part in the $`1`$-skeleton of $`\mathcal D_Y`$ is connected and has at most $`C_\varepsilon`$ vertices. It contains each boundary cycle completely or not at all. Choose in it a spanning tree $`\tau`$ that contains all edges but one of each of its boundary cycles, and choose a root in $`\tau`$. Let $`\mathcal V_Y`$ be the set of roots, $`\mathcal V=\bigcup\mathcal V_Y`$ over the big pieces, and $`S^*=S_g\setminus\mathcal V`$. Then

```math
|\mathcal V|\le\varepsilon\sum_Y|\chi(Y)|=\varepsilon(2g-2).
```

Collapse every tree $`\tau`$ to its root. The quotient of $`S_g`$ is again $`S_g`$, by a map that is a homeomorphism off the trees and is homotopic to the identity rel $`\mathcal V`$. An edge $`e=uu'`$ of $`\mathcal D_Y`$ outside the trees becomes an arc $`\bar e`$ with ends in $`\mathcal V_Y`$. In $`S^*`$ it is homotopic to the edge path $`w_e`$ from the root along the tree to $`u`$, along $`e`$, and along the tree of $`u'`$ to its root. The path meets $`\mathcal V`$ only at its ends. The arcs $`\bar e`$ have disjoint interiors. For each boundary cycle $`d`$ of $`Y`$ the one edge of $`d`$ outside the trees becomes a loop $`\ell_d`$, homotopic to $`d`$ and based at a root. Let $`\mathcal T_Y`$ contain one arc from each isotopy class in $`S^*`$ of those $`\bar e`$ that are not null-homotopic.

**Lemma 3.4.** The arcs of $`\mathcal T_Y`$ cut $`Y`$ (after the collapse) into triangles, and $`|\mathcal T_Y|=6g_Y-6+2n_Y+3|\mathcal V_Y|`$.

*Proof.* Let $`Y'`$ be the quotient of $`Y`$ by its trees. It is homotopy equivalent to $`Y`$, so $`\chi(Y')=\chi(Y)=2-2g_Y-n_Y\lt0`$. It has a cell structure with vertex set $`\mathcal V_Y`$ whose edges are the $`\bar e`$ and whose faces are the images of the triangles of $`\mathcal D_Y`$. A tree contains at most two sides of a triangle, so every face has one, two or three sides. Each loop $`\ell_d`$ is a side of one face. Every other edge is a side twice, and we call it internal.

A loop $`\ell_d`$ is not null-homotopic in $`Y'`$, and different loops $`\ell_d`$, $`\ell_{d'}`$ are not freely homotopic in $`Y'`$ up to orientation, because $`\chi(Y)\lt0`$. So a face with one side has an internal side. The same holds for a face with two sides. Its two sides are not the same edge, since otherwise $`Y'`$ would be a closed surface with one face and one edge, and $`\chi(Y')\gt0`$. As long as there is a face with one or two sides, remove an internal side of it and unite the face with the neighbouring face, which is a different one. The new face is a disc with at most three sides. It has at least one side, since otherwise $`Y'`$ would be a sphere. The removed edge is null-homotopic or isotopic to the other side of the face. The number of faces drops, so the process ends with a cell structure in which all faces are triangles. The loops $`\ell_d`$ are never removed.

The remaining arcs are essential and pairwise non-isotopic in $`S^*`$. Otherwise one or two of them would bound an open disc $`\Delta`$ without vertices in its interior, with $`b\in\{1,2\}`$ sides. The curves $`c_\beta`$ and the small pieces are disjoint from the arcs. They do not lie in $`\Delta`$, because an essential curve does not lie in a disc. So $`\Delta`$ is a union of faces of $`Y'`$. It is a polygon with $`b`$ sides, cut into $`T`$ triangles by $`E_0`$ diagonals. Euler's formula gives $`T=1+E_0`$, and counting sides gives $`3T=2E_0+b`$. So $`b=3+E_0\ge3`$, a contradiction.

Hence $`\mathcal T_Y`$ consists of the remaining arcs, up to the choice of representatives. If $`E`$ is their number and $`T`$ the number of triangles, then $`|\mathcal V_Y|-E+T=2-2g_Y-n_Y`$ and $`3T=2E-n_Y`$. This gives $`E=6g_Y-6+2n_Y+3|\mathcal V_Y|`$. $`\square`$

Let $`\mathcal L`$ consist of all circles $`c_\beta`$, the arcs in $`\mathcal T_Y`$ for big $`Y`$, and the interior curves of the pants decompositions of the small $`Y`$. These are pairwise disjoint, essential and pairwise non-isotopic in $`S^*`$. Let $`\mathcal Q\subset\mathcal L`$ be the set of closed curves in $`\mathcal L`$. The system $`\mathcal L`$ cuts $`S^*`$ into regions of three types:

* **(T)** triangles with vertices in $`\mathcal V`$,
* **(M)** annuli bounded by some $`c_\beta`$ and by a loop $`\ell_d`$ with one vertex on it,
* **(P)** pairs of pants bounded by curves in $`\mathcal Q`$.

On each side of a curve $`c\in\mathcal Q`$ there is a region of type (M) or (P).

## 4. Coding simple closed curves

Give $`S^*`$ a complete hyperbolic metric of finite area, in which the points of $`\mathcal V`$ are cusps. Realize $`\mathcal L`$ by geodesics. The arcs become geodesics that run into cusps. This metric is only a tool for topology and has nothing to do with $`X`$.

**Reference curves.** For each $`c\in\mathcal Q`$ let $`\kappa_c`$ be a curve of the following kind. On each side of $`c`$ choose a path that starts on $`c`$ and lies in the region on that side. If the region has type (M), the path runs to the vertex. If it has type (P), the path is an essential arc of the pair of pants from $`c`$ back to the same boundary component. The curve $`\kappa_c`$ follows the path on one side, crosses $`c`$ and follows the path on the other side. When a path returns to $`c`$, $`\kappa_c`$ crosses $`c`$ there and goes on along the path on the other side. So $`\kappa_c`$ is an arc between two vertices that crosses $`c`$ once, or an arc from a vertex to itself that crosses $`c`$ twice, or a closed curve that crosses $`c`$ twice. Replace it by its geodesic representative. It has a subarc $`k_c=k_c^-\cup k_c^+`$ that crosses $`c`$ at the common point of $`k_c^-`$ and $`k_c^+`$, where $`k_c^\pm`$ are the two chosen paths up to homotopy. The subarc $`k_c`$ passes every parameter of $`\kappa_c`$ at most once, apart from a possible common point of its ends.

**Lemma 4.1.** There are integers $`t_c(x)`$, for $`c\in\mathcal Q`$ and every isotopy class $`x`$ of simple closed curves in $`S^*`$ that is essential in $`S_g`$, with the following properties. Write $`n_\ell(x)=i(x,\ell)`$ for $`\ell\in\mathcal L`$, computed in $`S^*`$.

1. If some $`n_\ell(x)`$ is not zero, then $`x`$ is determined by the numbers $`n_\ell(x)`$, $`\ell\in\mathcal L`$, and $`t_c(x)`$, $`c\in\mathcal Q`$. If all $`n_\ell(x)`$ are zero, then $`x`$ is one of the curves in $`\mathcal Q`$.
2. If $`n_c(x)=0`$, then $`t_c(x)=0`$.
3. $`|t_c(x)|\le i(x,\kappa_c)+n_c(x)`$, with the intersection number in $`S^*`$.

*Proof.* Represent $`x`$ by a geodesic. If all $`n_\ell(x)`$ vanish, then $`x`$ lies in one region, or in $`\mathcal L`$, and is therefore isotopic to a curve in $`\mathcal Q`$. Curves around a vertex are excluded because they are not essential in $`S_g`$. Assume from now on that some $`n_\ell(x)\ne0`$.

*Pieces.* In each region $`x`$ consists of disjoint simple arcs without bigons with the sides. We claim that the numbers $`n_\ell(x)`$ determine these arcs up to an isotopy of the region that preserves the sides and fixes the vertices. In type (T) the arcs cut off corners, and their numbers are determined by the three side counts. In type (M) an arc cannot have both ends on $`c`$, because it would cut off a disc without vertex. An arc with both ends on the loop $`\ell_d`$ goes around $`c`$, and there is one such class. If there are $`m`$ arcs of this kind, then $`n_{\ell_d}=n_c+2m`$. In type (P) this is Dehn's classification. A pair of pants with boundary components $`1,2,3`$ has exactly six classes of essential simple arcs, one for each unordered pair of not necessarily different components. An arc from $`1`$ to $`1`$ meets every arc that joins $`2`$ to $`3`$, $`2`$ to $`2`$ or $`3`$ to $`3`$. So if the side counts satisfy $`n_1\gt n_2+n_3`$, there are $`n_2`$ arcs from $`1`$ to $`2`$, $`n_3`$ from $`1`$ to $`3`$ and $`(n_1-n_2-n_3)/2`$ from $`1`$ to $`1`$, and similarly for the other components. If no count exceeds the sum of the other two, all arcs join different components, and there are $`(n_1+n_2-n_3)/2`$ from $`1`$ to $`2`$, and so on. Disjoint arcs with given numbers in these classes are unique up to isotopy.

*Definition of* $`t_c`$. Fix an orientation of $`c`$ and name its sides $`+`$ and $`-`$. Let $`n=n_c(x)\ge1`$. Fix a lift $`\tilde c`$ of $`c`$ in the hyperbolic plane and the generator $`\gamma`$ of its stabilizer that translates in the direction of $`c`$. Let $`I^+`$ and $`I^-`$ be the two open intervals of the circle at infinity cut off by $`\tilde c`$, both ordered in the direction of $`\gamma`$. Let $`\tilde k_0`$ be the lift of $`k_c`$ that crosses $`\tilde c`$, for a fixed choice, and $`\tilde k_i=\gamma^i\tilde k_0`$. On the side $`+`$ it ends at a lift of a vertex, or on another lift of $`c`$, which cuts off a closed subinterval of $`I^+`$. Let $`K_i^+\subset I^+`$ be this point or closed interval, and define $`K_i^-\subset I^-`$ in the same way. The sets $`K_i^+`$, $`i\in\mathbb Z`$, are disjoint and increasing in $`i`$.

The lifts of $`x`$ that cross $`\tilde c`$ are ordered along $`\tilde c`$ as $`\dots,\xi_0,\xi_1,\dots`$ with $`\gamma\xi_j=\xi_{j+n}`$. After crossing $`\tilde c`$ to the side $`+`$, the lift $`\xi_j`$ leaves the adjacent lift of the region through a side, which cuts off an interval $`\Lambda_j^+\subset I^+`$. It is either equal to some $`K_i^+`$ or disjoint from the interiors of all of them, and it lies between two consecutive $`K_i^+`$ in the second case. Let $`m_j^+`$ be the integer $`m`$ such that $`\Lambda_j^+`$ equals $`K_m^+`$ or lies between $`K_m^+`$ and $`K_{m+1}^+`$. Define $`m_j^-`$ in the same way. Since the $`\xi_j`$ are disjoint, $`m_j^\pm`$ is nondecreasing in $`j`$, and $`m_{j+n}^\pm=m_j^\pm+1`$. Hence there are unique integers $`j^+,j^-`$ with

```math
m_j^\pm=\left\lfloor\frac{j-j^\pm}n\right\rfloor .
```

Put

```math
t_c(x)=\sum_{j=1}^n(m_j^+-m_j^-)=j^--j^+ .
```

The second equality holds because $`\sum_{j=1}^n\lfloor(j-a)/n\rfloor`$ drops by $`1`$ when $`a`$ grows by $`1`$. The value does not depend on the numbering of the $`\xi_j`$, which shifts $`j^+`$ and $`j^-`$ equally, nor on the choice of $`\tilde c`$. Replacing $`\tilde k_0`$ by $`\tilde k_i`$ changes all $`m_j^+`$ and $`m_j^-`$ by $`-i`$. If $`n_c(x)=0`$ put $`t_c(x)=0`$.

*Property 1.* An isotopy of $`x`$ lifts to the universal cover and moves the points by a bounded distance, so it does not change the ends of the $`\xi_j`$ at infinity. If $`x`$ has no bigons with the curves and arcs of $`\mathcal L`$ after the isotopy, then the lifts of these that $`\xi_j`$ crosses, and so the numbers $`m_j^\pm`$, are the same as before. Isotope $`x`$ in this way so that in each region, minus a thin annulus around each $`c\in\mathcal Q`$, it is a standard arc system determined by the numbers $`n_\ell`$. The end points on the arcs in $`\mathcal L`$ match in the only possible order. On the two sides of $`c\in\mathcal Q`$ the $`n`$ ends are labelled by $`j`$ modulo $`n`$, and the standard system determines which end is number $`j^+`$ (the first one after $`k_c^+`$) and which is number $`j^-`$. The number $`j^--j^+`$ therefore says how the two sets of ends are joined through the thin annulus, including the number of full turns. In detail, number the lifts so that $`j^+=0`$. In the universal cover of the thin annulus, the end of $`\xi_0`$ on the side $`+`$ is the first one that leads behind $`K_0^+`$, and the end of $`\xi_{t_c(x)}`$ on the side $`-`$ is the first one that leads behind $`K_0^-`$. Both are determined by the standard systems, and then the ends of every $`\xi_j`$ are. Disjoint arcs in an annulus that join the two boundary circles and whose lifts have prescribed ends are determined up to isotopy rel boundary. So $`x`$ is determined.

*Property 3.* Suppose $`m_j^+\gt m_j^-`$ and let $`m_j^-\lt i\lt m_j^+`$. Then $`K_i^+`$ lies before $`\Lambda_j^+`$, and $`K_i^-`$ lies after $`\Lambda_j^-`$. In type (M) the point $`K_i^-`$ may be an end point of $`\Lambda_j^-`$, but $`\xi_j`$ leaves through an inner point of its exit side. So $`\tilde k_i`$ and the part of $`\xi_j`$ between its two exit sides cross transversely. The case $`m_j^+\lt m_j^-`$ is symmetric. Hence $`\xi_j`$ crosses at least $`|m_j^+-m_j^-|-1`$ of the arcs $`\tilde k_i`$. Sum over $`j=1,\dots,n`$ and use the action of $`\gamma`$. The number of points in which $`\tilde k_0`$ crosses $`\bigcup_j\xi_j`$ is at least $`\sum_{j=1}^n|m_j^+-m_j^-|-n\ge|t_c(x)|-n`$. These points correspond to different parameters of $`\kappa_c`$ at which it crosses $`x`$ transversely. As $`x`$ and $`\kappa_c`$ are geodesics, the number of such parameters is $`i(x,\kappa_c)`$. If $`x`$ and $`\kappa_c`$ are the same closed geodesic, then there is no such parameter and $`i(x,\kappa_c)=0`$, so this remains true. $`\square`$

**Remark.** A Dehn twist about $`c`$ changes all $`m_j^+-m_j^-`$ by the same $`\pm1`$, so it changes $`t_c`$ by $`\pm n_c`$. A Dehn twist about another curve $`c'\in\mathcal Q`$ does not change the intervals $`\Lambda_j^\pm`$ at $`c`$, so it does not change $`t_c`$. Section 1 uses this for a pants decomposition of $`S_g`$ itself, where all regions have type (P).

## 5. Counting

For the random pair $`(x,s)`$ let $`x^\bullet`$ be the isotopy class of $`x_s`$ in $`S^*`$. It determines $`x`$, because $`x_s`$ is isotopic to $`x`$ in $`S_g`$. Consider the integer random variables $`n_\ell=n_\ell(x^\bullet)`$ and $`t_c=t_c(x^\bullet)`$, and let $`J\in\mathcal Q\cup\{0\}`$ be the curve $`x^\bullet`$ if all $`n_\ell`$ vanish and $`0`$ otherwise. By Lemma 4.1, $`x`$ is a function of $`J`$, the $`n_\ell`$ and the $`t_c`$. As $`x`$ is uniform on $`\Gamma`$, subadditivity of the entropy $`H`$ gives

```math
\log N=H(x)\le H(J)+\sum_{\ell\in\mathcal L\setminus\mathcal Q}H(n_\ell)+\sum_{c\in\mathcal Q\setminus\{c_\beta\}}\bigl(H(n_c)+H(t_c)\bigr)+\sum_\beta H(n_{c_\beta},t_{c_\beta}).\tag{5.1}
```

Here $`H(J)\le\log(3g-2)`$, since $`\mathcal Q`$ is a set of disjoint non-isotopic essential curves of $`S_g`$.

**Expectations.** For an arc or curve $`\ell`$ homotopic in $`S^*`$ to an edge path $`w`$, $`i(x^\bullet,\ell)\le\#(x_s\cap w)`$ with multiplicity, so $`\mathbb E\,i(x^\bullet,\ell)\le\varphi(w)`$.

* For $`\ell\in\mathcal T_Y`$ take the path $`w_e`$ of Section 3. An edge of $`\mathcal D_Y`$ occurs at most $`C_\varepsilon`$ times in all these paths together, because the trees have at most $`C_\varepsilon`$ vertices and the degrees are bounded.
* For the interior curves $`c`$ of a small $`Y`$, both $`c`$ and a reference curve $`\kappa_c`$, which stays in $`Y`$, are homotopic to closed edge paths of length at most $`C_\varepsilon`$ in $`\mathcal D_Y`$, as there are finitely many combinatorial types.
* For $`c=c_\beta`$ build $`\kappa_c`$ as follows. It passes along $`v_\beta'`$ once or twice. At an end of $`v_\beta'`$ on a cycle $`d=d_\beta^\pm`$ that belongs to a big $`Y`$, go along an edge of $`d`$ to a vertex of $`d`$ and then through the tree to its root. After the collapse this is a path in the region (M) from $`c_\beta`$ to the vertex. If $`d`$ belongs to a small $`Y`$, go along an edge of $`d`$ to a vertex $`z`$ of $`d`$, then around a closed edge path in $`\mathcal D_Y`$, based at $`z`$, that goes once around another boundary curve of the pair of pants next to $`d`$, and return. Together with $`v'_\beta`$ this is an essential arc in the region (P) from $`c_\beta`$ to itself. Again there are finitely many types, so the edge paths have length at most $`C_\varepsilon`$, and every edge of $`\mathcal D`$ is used at most $`C_\varepsilon`$ times for all $`\beta`$ together.

Let $`\omega_\beta`$ be the sum of $`\varphi`$ over the edges used in $`\kappa_{c_\beta}`$. By Lemma 4.1(3) and Lemma 3.1,

```math
\mathbb E\,n_{c_\beta}\le2\sqrt{a_\beta/h_\beta},\qquad \mathbb E|t_{c_\beta}|\le6\sqrt{a_\beta h_\beta}+\omega_\beta+2\sqrt{a_\beta/h_\beta}.\tag{5.2}
```

For the interior curves of small pieces, $`\mathbb E|t_c|\le\mathbb E\,i(x^\bullet,\kappa_c)+\mathbb E\,n_c`$. By Lemma 3.2 all the numbers $`\mathbb E\,n_\ell`$ with $`\ell\in\mathcal L\setminus\{c_\beta\}`$, $`\mathbb E|t_c|`$ with $`c\in\mathcal Q\setminus\{c_\beta\}`$, and $`\omega_\beta`$ have a sum of at most $`C_\varepsilon\sqrt{gF}`$. Moreover $`\sum_\beta\sqrt{a_\beta}\le\sqrt{qF}\le\sqrt{3gF}`$.

**Entropies.** Among distributions on $`\{0,1,2,\dots\}`$ with mean $`\mu`$ the geometric one has the largest entropy, so

```math
H\le\log(1+\mu)+\mu\log(1+1/\mu)\le1+\log(1+\mu).
```

For an integer variable $`t`$ with $`\mathbb E|t|\le\mu`$ we get $`H(t)\le2+\log(1+\mu)`$ by adding the sign.

**Lemma 5.1.** Let $`a\gt0`$, $`h\ge1`$, $`\omega\ge0`$. Let $`n\ge0`$ and $`t`$ be integer random variables with $`t=0`$ whenever $`n=0`$, and suppose $`\mathbb E\,n\le u`$ and $`\mathbb E|t|\le w`$, where $`u=2\sqrt{a/h}`$ and $`w=6\sqrt{ah}+\omega+u`$. Then $`H(n,t)\le C+2\log(1+\sqrt a+\omega)`$.

*Proof.* Let $`p=\mathbb P(n\ge1)\le\min(1,u)=:u_1`$ and $`y=\sqrt a+\omega`$. Given $`n\ge1`$, the mean of $`|t|`$ is at most $`w/p`$. Hence

```math
H(n,t)\le H(n)+H(t\mid\mathbf 1_{n\ge1})\le1+\log(1+u)+2+p\log(1+w/p),
```

where the last term is $`0`$ if $`p=0`$. The function $`p\log(1+w/p)`$ is increasing in $`p`$, so we may replace $`p`$ by $`u_1`$.

If $`u\ge1`$, we need a bound for $`(1+u)(1+w)\le2u(1+w)`$. Here $`u\le2\sqrt a`$, $`u\sqrt{ah}=2a`$ and $`u^2\le4a`$, so $`2u(1+w)\le4\sqrt a+24a+4\sqrt a\,\omega+8a\le40(1+y)^2`$.

If $`u\lt1`$, then $`\log(1+u)\le1`$ and $`1+w/u=2+3h+\omega/u`$. Since $`\log(A+B)\le1+\max(\log A,\log B)`$ for positive $`A,B`$, it is enough to bound $`u\log(2+3h)`$ and, if $`\omega\gt0`$, $`u\log(\omega/u)`$. The second is at most $`\log(1+\omega)+1/e`$. For the first, $`\psi(h)=h^{-1/2}\log(9+3h)`$ is decreasing for $`h\ge1`$, because $`6h/(9+3h)\lt2\lt\log12`$. Note $`h\gt4a`$. If $`4a\ge1`$, then $`u\log(9+3h)=2\sqrt a\,\psi(h)\le2\sqrt a\,\psi(4a)=\log(9+12a)\le\log12+2\log(1+\sqrt a)`$. If $`4a\lt1`$, it is at most $`\psi(1)=\log12`$. $`\square`$

**Conclusion.** By (5.2) and Lemma 5.1 each $`\beta`$ contributes at most $`C+2\log(1+y_\beta)`$ to (5.1), where $`y_\beta=\sqrt{a_\beta}+\omega_\beta`$. So the right side of (5.1) is at most

```math
\log(3g)+\sum_{i=1}^{D}\bigl(C+\log(1+y_i)\bigr),\qquad y_i\ge0,\quad\sum_iy_i\le C_\varepsilon\sqrt{gF},
```

where each $`y_\beta`$ is counted twice. The number of terms is

```math
D\le\sum_{Y\text{ big}}(6g_Y-6+2n_Y+3|\mathcal V_Y|)+\sum_{Y\text{ small}}2(3g_Y-3+n_Y)+2q .
```

Since $`\sum_Yn_Y=2q`$, this equals $`\sum_Y(6g_Y-6+3n_Y)+3|\mathcal V|=6g-6+3|\mathcal V|\le6(1+\varepsilon)(g-1)`$. This is the point of the construction. The $`2q`$ quantities attached to the tubes replace exactly the $`2q`$ dimensions that are lost by cutting.

The function $`D\mapsto D(C+\log(1+B/D))`$ is increasing. By concavity of the logarithm, with $`D_0=6(1+\varepsilon)(g-1)`$,

```math
\log N\le\log(3g)+D_0\Bigl(C+\log\Bigl(1+\frac{C_\varepsilon\sqrt{gF}}{D_0}\Bigr)\Bigr)\le\frac{D_0}2\log\frac Fg+C_\varepsilon g,
```

because $`\sqrt{gF}/D_0\le\sqrt{F/g}`$ and $`F\ge g`$. This proves Theorem 2.

If $`\varepsilon=1/(2g)`$, then $`|\chi(Y)|\le2g-2\lt1/\varepsilon`$ for all $`Y`$. All pieces are small, $`\mathcal V`$ is empty and $`D\le6g-6`$. So $`\log M(g,F)\le(3g-3)\log(F/g)+C_g`$ for $`F\ge g`$, with a constant $`C_g`$ depending on $`g`$. Together with Theorem 1 this proves the first part of Corollary 4.

For the second part consider $`k`$ curves with crossing number $`F\binom k2`$. If $`k\gt M(g,g)`$, then $`F\gt g`$ and $`k\le M(g,F)\le C_gF^{3g-3}`$, so the crossing number is at least $`c_gk^{2+1/(3g-3)}`$. Conversely let $`F=10g\,k^{1/(3g-3)}`$. By Theorem 1 there is a family of at least $`k`$ curves with average at most $`F`$. The expected average of a random subfamily of $`k`$ curves is the average of the family. So some subfamily has crossing number at most $`F\binom k2`$.

For Corollary 5 the lower bound is that of Corollary 4. For the upper bound we repeat Jörg's argument. On the given surface $`i(x,y)\le b\,\ell(x)\ell(y)`$ with a constant $`b`$, so $`\mathrm{cr}(S(L))\le\frac b2L^2(\#S(L))^2`$, and by [Mirzakhani](https://doi.org/10.4007/annals.2008.168.97) $`\#S(L)`$ has order $`L^{6g-6}`$.

## 6. Remarks

**The complete picture.** Baader, Jörg and Kosanović proved that $`\log\mathrm{sysp}_{g^\alpha}(g)`$ has order $`g^{(1+\alpha)/2}`$ for $`-1\lt\alpha\le1`$. At $`\alpha=1`$ this is linear in $`g`$. For $`\alpha\gt1`$ the order is $`g\log g`$ for every $`\alpha`$, and only the constant $`3(\alpha-1)`$ depends on $`\alpha`$. So the exponent $`(1+\alpha)/2`$ stops growing at $`\alpha=1`$.

**Crossing numbers.** Let $`\mathrm{Cr}(g,m)`$ be the least crossing number of $`m`$ pairwise non-isotopic simple closed curves on $`S_g`$. If $`g\to\infty`$ and $`(\log m)/g\to\infty`$, Corollary 3 says

```math
\mathrm{Cr}(g,m)=\binom m2\,g\,m^{(1+o(1))/(3g)} .
```

The bound of [Hubard and Parlier](https://arxiv.org/pdf/2504.00916v1#page=2), which holds for all closed curves, has order $`m^2(\log m)^2/g`$ here. Simple curves therefore miss it by a factor tending to infinity as soon as $`\log m`$ is much larger than $`g`$. For $`\log m`$ of order $`g^{(1+\alpha)/2}`$ with $`-1\lt\alpha\le1`$, Theorem 2 of Baader, Jörg and Kosanović shows that simple curves reach it up to a constant factor.

**Where connectedness is used.** For multicurves the statement is false. Fix $`g`$ and a pants decomposition. The multicurves with $`t_i\in\{1,\dots,T\}`$ copies of $`\alpha_i`$ are pairwise disjoint. In the proof this is excluded by property 2 of Lemma 4.1, which enters through Lemma 5.1.
