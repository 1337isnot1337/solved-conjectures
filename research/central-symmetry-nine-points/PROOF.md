# Nine points decide central symmetry

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3607)

A *convex body* is a compact convex set in the plane with nonempty interior. A set $`X\subset\mathbb R^2`$ is in *centrally symmetric convex position*, or *c.s.c. position*, if it is contained in the boundary of a centrally symmetric convex body. In 2010 K. Swanepoel asked whether there is a number $`k`$ such that a planar set is in c.s.c. position as soon as any $`k`$ of its points are. A. Garber and E. Roldán-Pensado (Periodica Mathematica Hungarica, 2018, arXiv:1801.07238) showed that $`k\ge9`$ if such a number exists, and left the existence open.

**Theorem 1.** Let $`X\subset\mathbb R^2`$ be bounded and not in c.s.c. position. Then some subset of $`X`$ with at most nine points is not in c.s.c. position.

So $`k=9`$ has the required property for all bounded sets, finite or infinite. With the example of Garber and Roldán-Pensado, $`9`$ is the least such number. Section 3 has another example, with integer coordinates. Unbounded sets have to be left out, see Section 4.

## 1. Possible centres

Let $`X`$ be bounded, not contained in a line, and contained in the boundary of $`K=\overline{\mathrm{conv}}\,X`$. For $`u\in\mathbb R^2`$ put

```math
h(u)=\sup_{x\in X}\langle x,u\rangle,\qquad g(u)=h(u)-h(-u)=\sup_X\langle\cdot,u\rangle+\inf_X\langle\cdot,u\rangle .
```

The function $`g`$ is odd and positively homogeneous. If $`X`$ lies in the disc of radius $`\rho`$ about $`0`$, then $`h`$ is Lipschitz with constant $`\rho`$, and

```math
|g(u)-g(v)|\le2\rho\,|u-v|. \tag{1}
```

Let $`S`$ be the unit circle. For $`x\in X`$ let $`N(x)=\{u\in S:\langle x,u\rangle=h(u)\}`$ be the set of unit normals of $`K`$ at $`x`$. Since $`x\in\partial K`$ and $`K`$ has interior points, $`N(x)`$ is a nonempty closed arc, possibly a single point, of length less than $`\pi`$. Define

```math
B_x=B_x(X)=\{p\in\mathbb R^2:\ \langle p,u\rangle>g(u)\ \text{ for all }u\in N(x)\}.
```

Since $`N(x)`$ is compact, $`B_x`$ is open. The reflection of $`X`$ in the point $`p/2`$ is $`p-X`$.

**Lemma 1.** Let $`x\in X`$ and $`p\in\mathbb R^2`$. Then $`p\in B_x(X)`$ if and only if $`x`$ is an interior point of $`\mathrm{conv}(X\cup(p-X))`$. The set $`X`$ is in c.s.c. position if and only if the sets $`B_x(X)`$, $`x\in X`$, do not cover the plane.

*Proof.* Let $`Q`$ be the closure of $`\mathrm{conv}(X\cup(p-X))`$. It has the same interior as the convex hull itself. Its support function is $`h_Q(u)=\max\{h(u),\langle p,u\rangle+h(-u)\}`$, and $`x`$ is an interior point of $`Q`$ if and only if $`\langle x,u\rangle\lt h_Q(u)`$ for all $`u\in S`$. For $`u\notin N(x)`$ this holds because $`\langle x,u\rangle\lt h(u)`$. For $`u\in N(x)`$ we have $`\langle x,u\rangle=h(u)`$, and the inequality says $`h(u)\lt\langle p,u\rangle+h(-u)`$, that is $`\langle p,u\rangle>g(u)`$. This proves the first claim.

If $`p`$ lies in no $`B_x`$, then $`X`$ is contained in the boundary of $`Q`$, which is a convex body symmetric about $`p/2`$. Conversely let $`X`$ be contained in the boundary of a convex body $`C`$ that is symmetric about $`p/2`$. Then $`Q\subset C`$, so no point of $`X`$ is an interior point of $`Q`$, and $`p`$ lies in no $`B_x`$. ∎

**Lemma 2.** Let $`p\in B_x\cap B_y`$, where $`x=y`$ is allowed. Then there is no $`u\in N(x)`$ with $`-u\in N(y)`$.

*Proof.* Otherwise $`\langle p,u\rangle>g(u)`$ and $`-\langle p,u\rangle>g(-u)=-g(u)`$. ∎

**Lemma 3.** If $`p\in B_x(X)`$, then there are $`a,b\in X`$ such that $`x`$ is an interior point of $`\mathrm{conv}(T\cup(p-T))`$ for $`T=\{x,a,b\}`$.

*Proof.* Choose the origin so that $`p=0`$. Then $`x`$ is an interior point of $`\mathrm{conv}(X\cup(-X))`$. By Steinitz's theorem there is a finite set $`F\subset X`$ with $`x\in F`$ such that $`x`$ is an interior point of the polygon $`Q=\mathrm{conv}(F\cup(-F))`$. This polygon is symmetric about $`0`$, so $`0`$ is an interior point of it, and no line through $`0`$ contains an edge.

Suppose first $`x\ne0`$. The ray from $`0`$ through $`x`$ leaves $`Q`$ at a point $`\mu x`$ with $`\mu>1`$, on an edge with end points $`s,t`$. The points $`s,t`$ are linearly independent, and $`x`$ is a combination of them with nonnegative coefficients whose sum is $`1/\mu\lt1`$. So $`x`$ is an interior point of the parallelogram $`\mathrm{conv}\{s,t,-s,-t\}`$. Vertices of $`Q`$ belong to $`F\cup(-F)`$, so $`s=\pm a`$ and $`t=\pm b`$ with $`a,b\in F`$.

If $`x=0`$, let $`s,t`$ be the end points of any edge of $`Q`$. Then $`0`$ is an interior point of the same parallelogram. ∎

## 2. Proof of Theorem 1

Let $`X`$ be bounded and not in c.s.c. position. Then $`X`$ is not contained in a line, because a bounded subset of a line lies on one side of some rectangle. If some $`x\in X`$ is an interior point of $`K`$, then by Steinitz's theorem it is an interior point of the convex hull of at most four points of $`X`$, and these points together with $`x`$ are not in c.s.c. position. So we may assume $`X\subset\partial K`$. By Lemma 1 the sets $`B_x`$, $`x\in X`$, cover the plane.

**Step 1.** *There are a point $`q`$, three different points $`x_1,x_2,x_3\in X`$ with $`q\in B_{x_1}\cap B_{x_2}\cap B_{x_3}`$, and $`u_i\in N(x_i)`$ such that $`0\in\mathrm{conv}\{u_1,u_2,u_3\}`$.*

For each $`x\in X`$ fix some $`u_x\in N(x)`$. Let $`\rho>0`$ be as in (1), and let $`E`$ be the closed disc of radius $`R=2\rho`$ about $`0`$. Finitely many of the sets $`B_x`$ cover $`E`$. Let $`(\varphi_x)`$ be a continuous partition of unity on $`E`$ subordinate to this finite cover, so $`\varphi_x(p)>0`$ only if $`p\in B_x`$. The map

```math
V(p)=\sum_x\varphi_x(p)\,u_x
```

is continuous on $`E`$, and $`V(p)`$ is a convex combination of vectors $`u_x`$ with $`p\in B_x`$.

Suppose that $`V`$ has no zero in $`E`$. By Brouwer's theorem the map $`p\mapsto-R\,V(p)/|V(p)|`$ of $`E`$ into itself has a fixed point $`p`$. Then $`|p|=R`$, and $`-p`$ is a positive multiple of $`V(p)`$. So $`-p/R`$ is a combination of vectors $`u_x`$ with $`p\in B_x`$ and with nonnegative coefficients. By Carathéodory's theorem for cones two of them are enough, so $`-p/R=\alpha u_x+\beta u_y`$ with $`\alpha,\beta\ge0`$ and $`p\in B_x\cap B_y`$. At least one of the coefficients is positive. Since $`g`$ is odd and homogeneous, (1) gives

```math
-R=\Bigl\langle p,-\frac pR\Bigr\rangle=\alpha\langle p,u_x\rangle+\beta\langle p,u_y\rangle>g(\alpha u_x)+g(\beta u_y)=g(\alpha u_x)-g(-\beta u_y)\ge-2\rho\,|\alpha u_x+\beta u_y|=-2\rho .
```

This contradicts $`R=2\rho`$. Hence $`V(q)=0`$ for some $`q\in E`$, and $`0`$ is a convex combination of vectors $`u_x`$ with $`q\in B_x`$. By Carathéodory's theorem at most three of them are needed. One is not enough, since $`u_x\ne0`$. If two were enough, they would be opposite to each other, which is impossible by Lemma 2. So there are three with positive coefficients, and they belong to three different points of $`X`$.

**Step 2.** *Choice of nine points.* For $`i=1,2,3`$ let $`T_i\ni x_i`$ be the set of at most three points of $`X`$ that Lemma 3 gives for $`q\in B_{x_i}(X)`$. Put $`Y=T_1\cup T_2\cup T_3`$. Then $`|Y|\le9`$. We show that $`Y`$ is not in c.s.c. position.

The set $`Y`$ is not contained in a line. Otherwise $`\mathrm{conv}(T_1\cup(q-T_1))`$ would be contained in two parallel lines and the strip between them, with $`x_1`$ on one of the two lines, and $`x_1`$ would not be an interior point. Also $`Y\subset\partial\,\mathrm{conv}Y`$, because an interior point of $`\mathrm{conv}Y`$ is an interior point of $`K`$. So Section 1 applies to $`Y`$. Let $`N_Y(x)`$ be the arcs of unit normals of $`\mathrm{conv}Y`$. Since $`Y\subset X`$, we have $`u_i\in N(x_i)\subset N_Y(x_i)`$. Since $`T_i\subset Y`$, the point $`x_i`$ is an interior point of $`\mathrm{conv}(Y\cup(q-Y))`$, so $`q\in B_{x_i}(Y)`$ by Lemma 1.

**Step 3.** *The sets $`B_{x_i}(Y)`$, $`i=1,2,3`$, cover the plane.* Let $`p\in\mathbb R^2`$ and $`v=p-q`$. Suppose that for some $`i`$ we have $`\langle v,u\rangle\ge0`$ for all $`u\in N_Y(x_i)`$. With the function $`g_Y`$ that belongs to $`Y`$ this gives $`\langle p,u\rangle\ge\langle q,u\rangle>g_Y(u)`$ for these $`u`$, so $`p\in B_{x_i}(Y)`$.

Otherwise there are $`w_i\in N_Y(x_i)`$ with $`\langle v,w_i\rangle\lt0`$ for $`i=1,2,3`$. Let $`u_i(\tau)`$, $`0\le\tau\le1`$, be a continuous motion from $`u_i`$ to $`w_i`$ inside the arc $`N_Y(x_i)`$. The set of all $`\tau`$ with $`0\in\mathrm{conv}\{u_1(\tau),u_2(\tau),u_3(\tau)\}`$ is closed. It contains $`0`$ but not $`1`$, because $`w_1,w_2,w_3`$ lie in an open half-plane bounded by a line through the origin. Let $`\tau^*\lt1`$ be its largest element. Then $`0`$ is not an interior point of the triangle with vertices $`u_i(\tau^*)`$, because it would stay in the triangle for slightly larger $`\tau`$. So $`0`$ lies on a side of this triangle, which may be degenerate. The side joins two unit vectors, hence $`u_i(\tau^*)=-u_j(\tau^*)`$ for some $`i\ne j`$. This contradicts Lemma 2 for $`Y`$, since $`q\in B_{x_i}(Y)\cap B_{x_j}(Y)`$.

By Lemma 1 the set $`Y`$ is not in c.s.c. position. ∎

## 3. Nine is best possible

Let $`X`$ consist of the nine points

```math
\begin{aligned}
&a_1=(17,0), &&a_2=(0,17), &&a_3=(-17,-17),\\
&b_1=(21,14), &&b_2=(-14,7), &&b_3=(-7,-21),\\
&c_1=(14,21), &&c_2=(-21,-7), &&c_3=(7,-14).
\end{aligned}
```

The linear map $`(x,y)\mapsto(-y,x-y)`$ has order $`3`$ and sends $`a_i,b_i,c_i`$ to $`a_{i+1},b_{i+1},c_{i+1}`$, with indices modulo $`3`$. The points are the vertices of a convex 9-gon, in the order $`a_1,b_1,c_1,a_2,b_2,c_2,a_3,b_3,c_3`$.

**Proposition 2.** The set $`X`$ is not in c.s.c. position, but every subset of eight points is.

*Proof.* Take $`q=0`$. The point $`a_1`$ is an interior point of the parallelogram with vertices $`\pm b_2=\pm(-14,7)`$ and $`\pm c_2=\pm(-21,-7)`$. Indeed the side from $`-b_2=(14,-7)`$ to $`-c_2=(21,7)`$ meets the first coordinate axis at $`(17.5,0)`$. So $`0\in B_{a_1}(X)`$, and by symmetry $`0\in B_{a_i}(X)`$ for all $`i`$. The vector $`u_1=(2,-1)`$ is a normal of $`\mathrm{conv}X`$ at $`a_1`$: the scalar products with $`a_1,b_1,c_1,\dots,c_3`$ are $`34,28,7,-17,-35,-35,-17,7,28`$. By symmetry there are normals $`u_2,u_3`$ at $`a_2,a_3`$ that are the images of $`u_1`$ under a linear map $`M`$ of order $`3`$ and its square, where $`M`$ has no eigenvalue $`1`$. So $`u_1+u_2+u_3=0`$. After division by the lengths we get unit normals with $`0`$ in their convex hull. Step 3 with $`Y=X`$ shows that $`X`$ is not in c.s.c. position.

For the subsets of eight points it is enough, by the symmetry of order $`3`$, to omit $`a_1`$, $`b_1`$ or $`c_1`$. The map $`(x,y)\mapsto(y,x)`$ preserves $`X`$ and exchanges $`b_1`$ and $`c_1`$, so $`a_1`$ and $`b_1`$ are enough.

- Without $`a_1`$ take $`p=(1,0)`$. The other eight points and their reflections $`p-x`$ lie on the boundary of the convex 12-gon with vertices $`(-21,-7)`$, $`(-20,-14)`$, $`(-13,-21)`$, $`(-7,-21)`$, $`(7,-14)`$, $`(15,-7)`$, $`(22,7)`$, $`(21,14)`$, $`(14,21)`$, $`(8,21)`$, $`(-6,14)`$, $`(-14,7)`$.
- Without $`b_1`$ take $`p=(-1,-1)`$. The other eight points and their reflections lie on the boundary of the convex 10-gon with vertices $`(-21,-7)`$, $`(-15,-22)`$, $`(-7,-21)`$, $`(7,-14)`$, $`(13,-8)`$, $`(20,6)`$, $`(14,21)`$, $`(6,20)`$, $`(-8,13)`$, $`(-14,7)`$.

Both polygons are symmetric about $`p/2`$. ∎

## 4. Remarks

- *Unbounded sets.* Let $`X`$ be the parabola $`\{(t,t^2)\}`$ and $`F\subset X`$ finite with at least three points. At $`(t,t^2)\in F`$ the vector $`u=(2t,-1)`$ is a normal of $`\mathrm{conv}F`$. For $`p=(0,P)`$ with large $`P`$ we have $`\langle p,u\rangle=-P\lt g_F(u)`$ at all points of $`F`$, so $`F`$ is in c.s.c. position. The whole parabola is unbounded, so it does not lie on the boundary of a convex body. Hence no number $`k`$ works if unbounded sets are allowed, and the question has to be read for bounded sets.
- *Certificates.* Steps 1 and 3 show that a bounded set $`X\subset\partial\,\overline{\mathrm{conv}}X`$ that is not contained in a line is not in c.s.c. position if and only if there are $`q`$, $`x_i`$ and $`u_i`$ as in Step 1.
- *Curves.* Garber and Roldán-Pensado proved that for a closed curve six points are enough.
