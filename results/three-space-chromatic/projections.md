# Projection intervals in the three-dimensional problem

This is a research consequence for [#1688](https://github.com/1337isnot1337/solved-conjectures/issues/1688). I use the [sphere theorem](sphere.md), the [area gap](consequences.md) and [Pelleriti's compatibility of translated spherical traces](https://lemmata.iol.berlin/three-space-nine). I give the rescaling and projection arguments here. I compared the projection statement with those sources and checked searches for spherical traces, unit-distance colourings, blow-ups and convex-hull projections on 12 December 2026. I found no match in this bounded search. This is an author check, without independent review or Lean verification.

## Statement

Suppose nine disjoint Borel sets $`A_i`$ cover almost all of three-space, with no pair at distance one in any set. The [three-dimensional transfer theorem](https://arxiv.org/abs/2610.18907) gives such a palette from a hypothetical arbitrary nine-colouring. Take any $`c_n\to p`$ in space and any $`r_n\downarrow0`$. Pass to joint local weak limits in $`L^2`$,

```math
 1_{A_i}(c_n+r_n x)\rightharpoonup F_i(x).
```

They are nonnegative and sum to one almost everywhere. The supports below are the closed supports of $`F_i(x)\,dx`$. For each label choose at most one nontrivial connected subset $`C_i`$ of its support. No regularity, path connectivity or lower bound on volume of these subsets is assumed. For a unit direction $`u`$ write

```math
 J_i(u)=\left(\inf_{x\in C_i} u\cdot x,\ \sup_{x\in C_i} u\cdot x\right).
```

**Projection restriction.** For any four chosen labels the four open intervals have empty common intersection on a set of directions of area fraction at least $`\eta`$, where $`\eta>0`$ is the five-colour uncovered area bound on the unit sphere. In particular the four convex hulls cannot all contain the same nontrivial segment.

There is also a joint restriction. Form a graph on the chosen labels, joining two if their projection intervals meet for almost every direction. For example, intersection of the two convex hulls in a nontrivial segment suffices. Then

* there is no complete graph on four vertices,
* two adjacent vertices have at most two common neighbours.

The second assertion includes the case of three pairwise nonadjacent common neighbours. Both conclusions have a uniform version below. In particular any nonempty family of graph triangles with each of its edges in a second triangle of the family must be a triangulated two-sphere on six to nine vertices. This last conclusion concerns a graph of **connected pieces of one rescaling limit**. The [persistent triples of Pokutta](https://lemmata.iol.berlin/three-space-color-bounds) are defined by volume integrals. Existence of such connected pieces for those triples has not been established.

## 1. A family of labels on the unit sphere

Let $`\sigma`$ denote uniform probability measure on the sphere. In a shell about $`c_n`$ write

```math
 H_{n,i}(u,t)=1_{A_i}(c_n+(1+r_nt)u).
```

By passing to a subsequence we have joint weak limits $`H_i`$ for $`d\sigma(u)\,dt`$ on every bounded $`t`$-range. They are nonnegative and sum to one almost everywhere. Let $`P(u)`$ consist of the labels having positive $`H_i(u,\cdot)`$ integral on some bounded interval. It is nonempty almost everywhere.

For almost every ordered unit chord $`(u,v)`$, the sets $`P(u)`$ and $`P(v)`$ are disjoint. Here and below the chord distribution is the uniform rotation of a fixed unit chord. To justify this, consider all joint weak limits of indicator functions on translated **unit** spheres whose centres approach $`p`$, restricting to spheres covered up to zero area. Use a countable norm-dense subfamily of this set of limits in the separable product $`L^2`$ space. By [Pelleriti, Section 2](https://lemmata.iol.berlin/three-space-nine), the union of their positive labels is disjoint across almost every chord. The statement is pairwise in the chosen traces and applies to a finite palette of any size. It suffices to see that this union includes $`P(u)`$ almost everywhere.

Fix a label $`i`$ and let $`E`$ be the directions where it is absent from this countable union. Every limiting trace vanishes in this coordinate almost everywhere on $`E`$, by norm density. Thus the integral on $`E`$ for covered unit spheres tends uniformly to zero as the centre tends to $`p`$, by weak subsequence compactness. Average over centres $`c_n+r_n x`$ for $`x`$ uniform in a fixed ball $`B_R=B(0,R)`$. Almost every such centre is admissible by Fubini. In the limit this gives

```math
 0=\int_E \int_{B_R} H_i(u,u\cdot x)\,dx\,d\sigma(u).
```

Indeed, writing $`v`$ for the original unit direction about the translated centre, the new direction $`u=(v+r_n x)/\|v+r_n x\|`$ differs uniformly from $`v`$ by $`O(r_n R)`$. The indicator of $`E`$ can be replaced by the one in the new direction at vanishing cost. Approximate it in $`L^1`$ by continuous functions, using that both directions are uniform after averaging $`x`$ by rotational invariance. The radial coordinate $`t=(\|v+r_nx\|-1)/r_n`$ has the same law as $`(\|e+r_n x\|-1)/r_n`$ for a fixed unit vector $`e`$, independently of $`u`$. This law tends in total variation to that of $`e\cdot x`$. In coordinates $`x=se+w`$, $`w\perp e`$, the change from $`s`$ to $`t`$ tends to the identity in $`C^1`$ uniformly on the ball. The sliced densities therefore converge almost everywhere with a common bound on a bounded domain, giving the assertion. We can now use weak convergence of $`H_{n,i}`$. The missing constant factor $`1/|B_R|`$ cancels against zero.

Since $`u\cdot x`$ has positive density on $`(-R,R)`$, taking integer $`R`$ proves the inclusion. This step avoids any assumption on colour traces on an individual exceptional sphere.

## 2. Why a projected slice excludes a label

We claim that for each $`i`$,

```math
 F_i(x) H_i(u,u\cdot x)=0
 \quad\text{for almost every }(x,u).
```

Two weak limits cannot simply be multiplied. The required compactness comes from the overlap kernel of two unit spheres.

Work with $`x\in B_R`$ and $`0<r<1/(2R)`$. Define an operator on the shell $`|t|\le R`$ by

```math
 T_r h(x)=\int_{S^2}
 h\left(\frac{rx+v}{\|rx+v\|},\frac{\|rx+v\|-1}{r}\right)\,d\sigma(v).
```

Use measure $`d\lambda_r=(1+rt)^2\,d\sigma\,dt`$ in the shell and ordinary volume on the ball. In coordinates $`y=(1+rt)u`$, $`d\lambda_r=dy/(4\pi r)`$. For a real function $`f`$ on the ball,

```math
 \|T_r^* f\|_{L^2(\lambda_r)}^2
 =\int_{B_R}\int_{B_R}
 \frac{f(x) f(z)}{2\|x-z\|}\,dx\,dz .
```

To verify the constant, extend $`f`$ by zero. With respect to volume in $`y`$ the push-forward of $`f(x)\,dx\,d\sigma(v)`$ under $`y=rx+v`$ has density $`\sigma*f_r`$, where $`f_r(y)=r^{-3} f(y/r)`$. The density of a difference of independent uniform unit vectors is $`1/(8\pi\|y\|)`$ inside radius two, since the squared length is uniform on $`[0,4]`$. Expand the squared convolution norm and multiply by $`4\pi r`$ to convert to the squared adjoint norm. All differences $`r(x-z)`$ are inside radius two. This proves the formula first for smooth compactly supported functions, then for all $`L^2`$ inputs by density. The kernel on the right is square integrable on the product of the balls. In particular it defines a compact operator, and the adjoint norms are uniformly bounded.

Write $`F_{n,i}(x)=1_{A_i}(c_n+r_n x)`$. The independence hypothesis gives

```math
 \int_{B_R} F_{n,i}\, T_{r_n}H_{n,i}\,dx=0.
```

Replacing $`F_{n,i}`$ by $`F_i`$ costs $`o(1)`$. Indeed the adjoint norm of their difference tends to zero by the compact kernel identity, and the shell functions have bounded norm.

For fixed smooth $`f`$ supported compactly in the ball, the adjoint has the formula

```math
 T_r^* f(u,t)=
 \int_{w\perp u,\,\|w\|\lt R}
 f\left(w+\left(t+\frac{1-\sqrt{1-r^2\|w\|^2}}r\right)u\right)
 \frac{dw}{\sqrt{1-r^2\|w\|^2}} .
```

In fact the points $`x`$ with $`\|(1+rt)u-rx\|=1`$ on the bounded branch have this displayed argument. Equivalently, in the convolution formula for the adjoint, parametrize the near hemisphere of $`v`$ by its transverse coordinate $`-rw`$. The other hemisphere cannot contribute. It follows by dominated convergence that the adjoint tends strongly in $`L^2(d\sigma\,dt)`$ to $`\int_{u^\perp} f(w+tu)\,dw`$. This extends to every fixed $`L^2(B_R)`$ input by uniform boundedness and the uniform comparability of the shell measures.

Take $`f=F_i`$ restricted to the ball. The measure factor $`(1+r_nt)^2`$ tends uniformly to one. Pairing this strong limit with the weak shell limit gives

```math
 \int_{S^2}\int_{B_R} F_i(x)H_i(u,u\cdot x)\,dx\,d\sigma(u)=0.
```

Nonnegativity and exhaustion by balls prove the claim.

## 3. Connected sets and open dense projections

Fix a direction outside the null sets in Sections 1 and 2. Let $`O_i`$ be the union of all open intervals on which $`H_i(u,\cdot)`$ vanishes almost everywhere. It vanishes almost everywhere on their union by second countability.

For almost every $`u`$, the projection of $`F_i 1_{B_R}\,dx`$ onto $`u`$ has a **continuous** density $`D_{u,R}(t)`$ for every integer $`R>0`$. Indeed the one-dimensional Fourier transform of the density is $`\widehat{F_i1_{B_R}}(\rho u)`$. Thus

```math
 \int_{S^2}\int_{\mathbb R}
 \rho^2 \left|\widehat{F_i1_{B_R}}(\rho u)\right|^2\,d\rho\,d\sigma(u)
 <\infty
```

by polar coordinates and Plancherel. The projected density is bounded with compact support, so for almost every direction it belongs to the one-dimensional Sobolev space $`H^1`$ and has a continuous representative.

Take $`u`$ in this common full-measure set as well. Section 2 gives $`D_{u,R}(t)H_i(u,t)=0`$ almost everywhere. Hence $`\{D_{u,R}>0\}\subset O_i`$. The projection of any point in the support of $`F_i`$ lies in $`\overline{O_i}`$. Indeed, inside a large enough ball every neighbourhood of the point has positive mass, so every interval around its projection has positive projected mass. This only asserts **density** of the open set along the projected support.

Connectedness gives $`J_i(u)\subset\overline{O_i}`$. Consequently, if a family of chosen labels has a common open interval in its projections, their $`O_i`$ have a common nonempty open subinterval there. This follows by finite intersection of relatively open dense sets. On that subinterval almost all shell parameters must use a label outside the family. In particular $`P(u)`$ escapes the family.

## 4. The graph restrictions

For any four chosen labels, at every good direction with common open intersection we can select the first member of $`P(u)`$ outside these labels. This uses at most five colours and separates almost every chord with both ends in the selected domain. All the direction sets are measurable, since projection endpoints can be computed on countable dense subsets. The small-rotation argument in the [area gap proof](consequences.md) supplies actual independent Borel sets on removing a null set from each class. The area fraction of the domain is therefore at most $`1-\eta`$.

Pairwise intersecting finite families of open intervals have nonempty common intersection. Four pairwise adjacent vertices would therefore contradict the preceding bound. More quantitatively, on any four vertices the sum over the six pairs of the area fractions where that pair fails to intersect is at least $`\eta`$.

Now consider adjacent vertices $`a,b`$ with three common neighbours $`c,d,e`$. Wherever all seven required pairs have intersecting intervals, the palette must escape each of

```math
 \{a,b,c\},\qquad\{a,b,d\},\qquad\{a,b,e\}.
```

Select an outside label if possible, using the four labels outside these five. Otherwise the palette contains at least two of $`c,d,e`$. Give all such directions a single fifth colour. Any two of these palettes intersect, so the colouring still separates almost every unit chord. Once again the selected domain has area fraction at most $`1-\eta`$. The sum over the seven pairs of the exceptional area fractions is at least $`\eta`$, which rules out this graph. In particular both graph restrictions hold even when adjacency means that the exceptional area fraction is strictly less than $`\eta/7`$.

## 5. Which triangle families could survive?

Work in either of the two graphs. Take any nonempty family of distinct graph triangles in which every used edge is in at least two members. Restrict to its vertices and edges. Write $`m,e,f`$ for their numbers of vertices, edges and triangles. Every edge has exactly two incident triangles. The link of a vertex is a simple graph of degree two, and it has no triangle by the four-clique exclusion. Each vertex therefore has degree at least four, and each component needs at least six vertices. For the latter, a five-vertex component of minimum degree four would be complete. There is only one component.

The link is a single cycle. Otherwise it uses at least eight neighbours and hence all eight other available labels. A vertex of that link can have only two neighbours besides the central vertex, since the corresponding central edge has at most two common neighbours in the ambient graph. This contradicts minimum degree four. Thus the family triangulates a connected closed surface.

For each triangle, the sum of the three vertex degrees is at most $`m+6`$. There are six internal incidences, exactly three other vertices adjacent to two vertices of the triangle, and each remaining vertex contributes at most one. Sum this inequality over triangles. Each vertex is counted as many times as its degree, so by Cauchy–Schwarz

```math
 \frac{4e^2}{m}\le\sum_x d(x)^2\le f(m+6),
 \qquad 3f=2e .
```

The Euler characteristic is therefore

```math
 m-e/3 \ge \frac{m(12-m)}{18}>1
 \qquad(6\le m\le9).
```

By the classification of closed surfaces it is a sphere. Moreover no extra graph edge on these vertices can be present. Any two nonadjacent vertices share a neighbour since two disjoint closed neighbourhoods would use at least ten vertices. Adding their edge would give a third common neighbour on an existing edge. Every graph triangle there is already a face for the same reason.

This argument leaves, for instance, the octahedral graph. It does not exclude nine colours in space.
