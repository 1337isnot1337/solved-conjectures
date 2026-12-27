# Extreme bodies of constant width: Hynd’s conjecture

## Result

All bodies of constant width here have width one. Let $`K\subset\mathbb R^d`$ be such a body with support function $`H`$. The matrix $`D^2H(u)`$ exists for almost every $`u\in S^{d-1}`$. Let $`R_K(u)`$ be its restriction to $`u^\perp`$. Its eigenvalues are the principal radii of curvature at $`u`$, and they lie in $`[0,1]`$. The body $`K`$ is *extreme* if $`K=(1-t)K_0+tK_1`$ with $`0<t<1`$ and $`K_0,K_1`$ of constant width one forces $`K_1`$ to be a translate of $`K_0`$.

Hynd conjectured that $`K\subset\mathbb R^3`$ is extreme if and only if, for almost every $`u`$, the smallest eigenvalue of $`R_K(u)`$ is 0 or the largest is 1.

**Theorem 1.** Let $`d\ge3`$ and $`\varepsilon>0`$. There are an extreme body $`K\subset\mathbb R^d`$ of constant width one and a closed set $`A\subset S^{d-1}`$ with $`|S^{d-1}\setminus A|<\varepsilon`$ such that $`R_K(u)=\tfrac12I`$ for almost every $`u\in A`$. The body can be chosen within Hausdorff distance $`\varepsilon`$ of the ball of radius $`\tfrac12`$.

So the condition is not necessary, and the conjecture is false. All principal radii of an extreme body can equal $`\tfrac12`$ in almost all directions. Ali Uyar [disproved the conjecture earlier](https://aliuyar.dev/math/hynd-constant-width-extreme-disproof-lean4/), on 2 December 2026, by a different construction in $`\mathbb R^3`$.

**Theorem 2.** For $`d=3`$ the condition is sufficient.

This was also [proved earlier](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/discrete-geometry-and-tilings/s0777-constant-width-extremality/PROOF.md), on 17 December 2026, in the Kiwi collection. That proof uses the Bochner identity.

The reason for the failure is topological. In the circle, a set $`A`$ of positive measure cuts its complement into arcs, and an extreme body cannot have $`0<R_K<1`$ on $`A`$. For $`d\ge3`$ a closed set $`A`$ of almost full measure can have a connected and dense complement $`U`$. We construct a body for which every eigenvalue of $`R_K`$ is 0 or 1 almost everywhere on $`U`$. In any decomposition of $`K`$ the summands are then determined on $`U`$ up to a single translation, and by density everywhere.

## 1. Notation

For $`g\in C^{1,1}(S^{d-1})`$ let $`G(x)=|x|\,g(x/|x|)`$ be its extension to $`\mathbb R^d\setminus\{0\}`$ that is homogeneous of degree one. For almost every $`u\in S^{d-1}`$ let $`L_g(u)`$ be the restriction of $`D^2G(u)`$ to $`u^\perp`$. In terms of the sphere, $`L_g=\nabla^2g+gI`$. Since $`D^2G(u)u=0`$, the matrix $`D^2G(u)`$ is determined by $`L_g(u)`$. Two facts are used.

**(1)** *Let $`g\in C^{1,1}(S^{d-1})`$ be odd with $`-\tfrac12I\le L_g\le\tfrac12I`$ almost everywhere. Then $`\tfrac12+g`$ is the support function of a body $`K`$ of constant width one, and $`R_K=\tfrac12I+L_g`$.* The function $`H(x)=\tfrac12|x|+G(x)`$ is homogeneous of degree one and its second derivative is nonnegative almost everywhere, so it is convex. Also $`H(x)+H(-x)=|x|`$.

**(2)** *If $`h_0,h_1`$ are the support functions of two bodies of constant width one, then $`g=h_1-h_0`$ is odd and of class $`C^{1,1}`$ on the sphere.* For the support function $`H`$ of such a body both $`H`$ and $`|x|-H(x)=H(-x)`$ are convex. So $`H`$ is of class $`C^{1,1}`$ away from the origin, and $`0\le R_K\le I`$ almost everywhere.

## 2. The set A

Fix $`e\in S^{d-1}`$ and a dense sequence $`x_1,x_2,\dots`$ in the sphere. Let $`\Gamma_j`$ be a great circle through $`e`$ and $`x_j`$, and let $`U_j`$ be the open $`r_j`$-neighbourhood of $`\Gamma_j`$ in $`S^{d-1}`$. Then $`U_j=-U_j`$, and $`U_j`$ is connected and contains $`e`$. Since $`d\ge3`$, the measure of $`U_j`$ tends to 0 with $`r_j`$. Choose $`r_j`$ so small that $`U=\bigcup_jU_j`$ has measure less than $`\varepsilon`$. The set $`U`$ is open, connected, dense and symmetric. Put $`A=S^{d-1}\setminus U`$.

## 3. A complete metric space

Let $`V_0`$ be the set of all odd $`\psi\in C^{1,1}(S^{d-1})`$ such that

- $`\psi=0`$ and $`\nabla\psi=0`$ on $`A`$, and
- there is an open symmetric set $`W\subseteq U`$ with $`|U\setminus W|=0`$ such that $`\psi`$ is of class $`C^2`$ on $`W`$ and all eigenvalues of $`L_\psi(u)`$ lie in the open interval $`(-\tfrac12,\tfrac12)`$ for every $`u\in W`$.

The zero function is in $`V_0`$. Let $`V`$ be the closure of $`V_0`$ in $`C^1(S^{d-1})`$. With the $`C^1`$ norm, $`V`$ is a nonempty complete metric space.

**(3)** *Let $`\psi\in V`$. Then $`\psi`$ is odd and of class $`C^{1,1}`$, $`-\tfrac12I\le L_\psi\le\tfrac12I`$ almost everywhere, and $`L_\psi=0`$ almost everywhere on $`A`$.*

*Proof.* Let first $`\psi\in V_0`$ with extension $`\Psi`$. On the cone over $`A`$ the Lipschitz map $`\nabla\Psi`$ vanishes. At a density point of this cone where $`\nabla\Psi`$ is differentiable, the derivative is 0. So $`L_\psi=0`$ almost everywhere on $`A`$, and the bounds hold almost everywhere on the sphere. Hence $`\tfrac12|x|\pm\Psi`$ are convex, by the argument for (1). Convexity, oddness and the vanishing of $`\psi`$ and $`\nabla\psi`$ on $`A`$ pass to $`C^1`$ limits. For $`\psi\in V`$ the two convex functions $`\tfrac12|x|\pm\Psi`$ have sum $`|x|`$, so $`\Psi`$ is of class $`C^{1,1}`$ away from 0 and satisfies the bounds. The first argument then gives $`L_\psi=0`$ almost everywhere on $`A`$. ∎

For $`\psi\in V`$ put

```math
I(\psi)=\int_U\mathop{\mathrm{tr}}(\tfrac14I-L_\psi(u)^2)\,du .
```

By (3) the integrand is nonnegative. It is 0 at $`u`$ exactly when every eigenvalue of $`L_\psi(u)`$ is $`\tfrac12`$ or $`-\tfrac12`$.

**(4)** *The functional* $`I`$ *is upper semicontinuous on* $`V`$ *in the norm above.* Let $`\psi_k\to\psi`$ in $`C^1`$. The matrices $`D^2\Psi_k`$ are bounded on $`\{1<|x|<2\}`$ and converge to $`D^2\Psi`$ as distributions, so they converge weakly in $`L^2`$. The function $`\int|D^2\Psi|^2`$ over the part of the cone over $`U`$ in $`\{1<|x|<2\}`$ is weakly lower semicontinuous. By homogeneity it is a positive constant times $`\int_U\mathop{\mathrm{tr}}L_\psi^2`$.

## 4. Oscillations

**Lemma 1.** *For every $`\psi\in V_0`$ and $`\eta>0`$ there is a $`\psi'\in V_0`$ with $`\|\psi'-\psi\|_{C^1}<\eta`$ and $`I(\psi')<\eta`$.*

*Proof.* Let $`0<\theta<\tfrac14`$. We construct $`\psi_0=\psi,\psi_1,\dots,\psi_{d-1}\in V_0`$ and open symmetric sets $`G_0\supseteq G_1\supseteq\dots\supseteq G_{d-1}`$ with the following properties. The function $`\psi_m`$ belongs to $`V_0`$ with a set $`W_m\supseteq G_m`$, we have $`|U\setminus G_m|\le m\theta`$ and $`\|\psi_m-\psi\|_{C^1}\le m\theta`$, and for each $`u\in G_m`$ at least $`m`$ eigenvalues of $`L_{\psi_m}(u)`$, counted with multiplicity, have absolute value greater than $`\tfrac12-\theta`$. For $`m=0`$ let $`W_0`$ be the set $`W`$ of $`\psi`$ and $`G_0=W_0`$.

Suppose that $`\psi_m`$ and $`G_m`$ are given with $`m<d-1`$. Call $`x\in G_m`$ *good* if at least $`m+1`$ eigenvalues of $`L_{\psi_m}(x)`$ have absolute value greater than $`\tfrac12-\theta`$. By continuity of the eigenvalues the good points form an open set.

Let $`x\in G_m`$ not be good. Choose an orthonormal basis $`e_1,\dots,e_{d-1}`$ of $`x^\perp`$ in which $`L_{\psi_m}(x)`$ is diagonal with entries $`\lambda_1,\dots,\lambda_{d-1}`$ and $`|\lambda_i|>\tfrac12-\theta`$ for $`i\le m`$. Put $`\lambda=\lambda_{m+1}`$. Since $`|\lambda_i|<\tfrac12`$ for all $`i`$, we can choose $`\sigma\in(0,\theta/2)`$ so small that $`|\lambda|<\tfrac12-\sigma`$, that $`|\lambda_i|<\tfrac12-\sigma`$ for all $`i`$, and that $`|\lambda_i|>\tfrac12-\theta+\sigma`$ for $`i\le m`$. Put

```math
\alpha=-(\tfrac12-\sigma)-\lambda<0,\qquad\beta=\tfrac12-\sigma-\lambda>0 .
```

Let $`w:\mathbb R\to\mathbb R`$ be a periodic $`C^{1,1}`$ function whose second derivative takes only the values $`\alpha`$ and $`\beta`$ away from a discrete set $`J`$. Such a $`w`$ exists. Take a periodic step function with values $`\alpha`$ and $`\beta`$ and mean 0, take its periodic primitive with mean 0, and take a primitive of that. Let $`f`$ be a smooth function near $`x`$ on the sphere with $`\nabla f(x)=e_{m+1}`$.

Let $`B\subset G_m`$ be a closed geodesic ball about $`x`$ in which $`\nabla f\ne0`$, and let $`\chi`$ be a smooth function with values in $`[0,1]`$, supported in the interior of $`B`$. For $`s\ge1`$ put $`\omega_s(u)=\chi(u)\,s^{-2}w(sf(u))`$. Then $`\|\omega_s\|_{C^1}=O(1/s)`$, and away from the set $`N_s=\{u\in\mathop{\mathrm{supp}}\chi:sf(u)\in J\}`$ the function $`\omega_s`$ is of class $`C^2`$ with

```math
L_{\omega_s}=\chi\,w''(sf)\,\nabla f\otimes\nabla f+O(1/s).
```

The constants in $`O`$ depend on $`\chi`$, $`f`$ and $`w`$ but not on $`s`$ or $`u`$. The set $`N_s`$ is closed. It has measure 0, since $`\nabla f\ne0`$ on $`B`$. As $`B`$ shrinks to $`x`$, the matrix $`L_{\psi_m}`$ on $`B`$ tends to its value at $`x`$, and $`\nabla f\otimes\nabla f`$ tends to $`e_{m+1}\otimes e_{m+1}`$. So if $`B`$ is small enough, and then $`s`$ is large enough depending on $`\chi`$, we have in $`B\setminus N_s`$

```math
L_{\psi_m+\omega_s}(u)=\mathop{\mathrm{diag}}(\lambda_1,\dots,\lambda_{d-1})+\tau(u)\,e_{m+1}\otimes e_{m+1}+E(u),\qquad\tau=\chi\,w''(sf)\in[\alpha,\beta],\quad|E(u)|<\tfrac\sigma2 .
```

(Here the tangent spaces near $`x`$ are identified with $`x^\perp`$ by an orthonormal frame.) The first two terms form a diagonal matrix with entries in $`[-\tfrac12+\sigma,\tfrac12-\sigma]`$. The error $`E`$ moves each eigenvalue, in increasing order, by less than $`\sigma/2`$, and the same holds for the absolute values of the eigenvalues in increasing order, which are the singular values. So all eigenvalues of $`L_{\psi_m+\omega_s}`$ lie in $`(-\tfrac12,\tfrac12)`$ on $`B\setminus N_s`$. Where $`\chi=1`$, we have $`\lambda+\tau=\pm(\tfrac12-\sigma)`$. There the $`m+1`$ first diagonal entries have absolute value at least $`\tfrac12-\theta+\sigma`$, because $`2\sigma<\theta`$. So at least $`m+1`$ eigenvalues of $`L_{\psi_m+\omega_s}`$ have absolute value greater than $`\tfrac12-\theta`$.

Around every point of $`G_m`$ that is not good, all sufficiently small balls $`B`$ are of this kind. Around every good point all sufficiently small balls consist of good points. By Vitali’s covering theorem, applied in an open hemisphere, there are finitely many closed balls $`B_1,\dots,B_n\subset G_m`$ of these two types such that $`\pm B_1,\dots,\pm B_n`$ are pairwise disjoint and cover $`G_m`$ up to measure $`\theta/2`$. In each ball $`B_i`$ of the first type choose $`\chi_i`$ equal to 1 on an open set that misses only a small part of $`B_i`$, so that these parts and their reflections have total measure less than $`\theta/2`$. Then choose one large $`s`$ for all of them. Let $`\psi_{m+1}`$ be the sum of $`\psi_m`$, of the functions $`\omega_{s,i}(u)`$ and of the functions $`-\omega_{s,i}(-u)`$. It is odd. Since $`L_g(-u)=-L_g(u)`$ for odd $`g`$, the statements about absolute values hold in $`-B_i`$ as well. The support of $`\psi_{m+1}-\psi_m`$ is a compact subset of $`U`$, so $`\psi_{m+1}`$ and its gradient vanish on $`A`$. Let $`W_{m+1}`$ be $`W_m`$ without the finitely many closed null sets $`\pm N_{s,i}`$. Then $`\psi_{m+1}\in V_0`$ with the set $`W_{m+1}`$. For large $`s`$ the $`C^1`$ distance to $`\psi_m`$ is at most $`\theta`$. Let $`G_{m+1}`$ be the union of the interiors of the balls $`\pm B_i`$ of the second type and of the interiors of the sets $`\{\chi_i=1\}`$ without $`N_{s,i}`$, with their reflections. It has the required properties.

For $`m=d-1`$ all eigenvalues of $`L_{\psi_{d-1}}`$ on $`G_{d-1}`$ have absolute value greater than $`\tfrac12-\theta`$. Hence the integrand of $`I`$ is at most $`(d-1)\theta`$ there, and it is at most $`(d-1)/4`$ elsewhere. So $`I(\psi_{d-1})\le(d-1)\theta|U|+\tfrac{(d-1)^2}4\theta`$. Take $`\psi'=\psi_{d-1}`$ with $`\theta`$ small. ∎

**Lemma 2.** *The set of $`\psi\in V`$ with $`I(\psi)=0`$ is dense in $`V`$.*

*Proof.* By (4) the set $`\{\psi\in V:I(\psi)<1/n\}`$ is open in $`V`$. It is dense, by Lemma 1 and the density of $`V_0`$. By Baire’s theorem the intersection of these sets over all $`n`$ is dense. ∎

## 5. Proof of Theorem 1

By Lemma 2 there is a $`\psi\in V`$ with $`I(\psi)=0`$ and $`\|\psi\|_{C^1}<\varepsilon`$. By (3) and (1) the function $`\tfrac12+\psi`$ is the support function of a body $`K`$ of constant width one with $`R_K=\tfrac12I+L_\psi`$. Its Hausdorff distance from the ball of radius $`\tfrac12`$ is $`\max|\psi|<\varepsilon`$, and $`R_K=\tfrac12I`$ almost everywhere on $`A`$. Since $`I(\psi)=0`$, for almost every $`u\in U`$ every eigenvalue of $`R_K(u)`$ is 0 or 1.

Let $`K=(1-t)K_0+tK_1`$ with $`0<t<1`$ and $`K_0,K_1`$ of constant width one. Then $`R_K=(1-t)R_{K_0}+tR_{K_1}`$ almost everywhere, and $`0\le R_{K_i}\le I`$ by (2). Consider almost any $`u\in U`$. If $`R_K(u)v=0`$, then the nonnegative numbers $`\langle R_{K_i}(u)v,v\rangle`$ are 0, so $`R_{K_i}(u)v=0`$. If $`R_K(u)v=v`$, then the same argument for $`I-R_{K_i}(u)`$ gives $`R_{K_i}(u)v=v`$. The space $`u^\perp`$ is spanned by such vectors. So $`R_{K_0}=R_{K_1}`$ almost everywhere on $`U`$.

Let $`g`$ be the difference of the support functions of $`K_1`$ and $`K_0`$ on the sphere, with extension $`G`$. By (2), $`\nabla G`$ is locally Lipschitz away from the origin. We have $`D^2G=0`$ almost everywhere on the cone over $`U`$. This cone is open and connected, so $`\nabla G`$ is equal to a constant $`a`$ there. Since $`U`$ is dense, $`\nabla G=a`$ everywhere away from the origin, and by homogeneity $`G(x)=\langle\nabla G(x),x\rangle=\langle a,x\rangle`$. So $`K_1=K_0+a`$, and $`K`$ is extreme. ∎

## 6. Proof of Theorem 2

Let $`d=3`$. Suppose that for almost every $`u`$ the smallest eigenvalue of $`R_K(u)`$ is 0 or the largest is 1. Let $`K=(1-t)K_0+tK_1`$ as before, and let $`g`$ be the difference of the support functions of $`K_1`$ and $`K_0`$, with extension $`G`$. As in Section 5, for almost every $`u`$ there is a unit vector $`v\in u^\perp`$ with $`R_{K_0}(u)v=R_{K_1}(u)v`$, that is, $`L_g(u)v=0`$. So

**(5)** $`D^2G`$ has rank at most one almost everywhere.

We use the following theorem of Kirchheim and Pakzad (Pakzad 2004, restated as Proposition 1.3 of [Liu and Pakzad](https://arxiv.org/pdf/1302.0075)). *Let $`\Omega\subset\mathbb R^2`$ be a bounded convex domain, and let $`F\in W^{1,2}(\Omega,\mathbb R^2)`$ have a symmetric derivative of determinant 0 almost everywhere. Then $`F`$ is continuous, and each $`x\in\Omega`$ has a neighbourhood on which $`F`$ is constant or lies on a segment that joins two boundary points of $`\Omega`$ and on which $`F`$ is constant.*

**(6)** *Let $`p\in S^2`$. Then $`\nabla G`$ is constant near $`p`$, or it is constant on a great circle through $`p`$.*

*Proof.* For $`y\in p^\perp`$ put $`\varphi(y)=G(p+y)`$. The Hessian of $`\varphi`$ is the restriction of $`D^2G(p+y)`$ to $`p^\perp`$. By (5) and Fubini’s theorem, together with the homogeneity of $`G`$, it has determinant 0 for almost every $`y`$. Apply the theorem to $`F=\nabla\varphi`$ in the disc of radius $`n`$ about 0 in $`p^\perp`$, for each $`n`$.

If $`\nabla\varphi`$ is constant near 0, then $`\varphi`$ is affine near 0. So $`G`$ is linear near $`p`$, and $`\nabla G`$ is constant near $`p`$.

Otherwise, for each $`n`$ there is a segment through 0 that joins two boundary points of the disc of radius $`n`$ and on which $`\nabla\varphi`$ is constant. It is a diameter. By compactness of the directions and continuity of $`\nabla\varphi`$, there is a line $`\mathbb Rv`$ with $`v\in p^\perp`$, $`|v|=1`$, on which $`\nabla\varphi`$ is equal to a constant $`b\in p^\perp`$. Write $`\nabla G(p+sv)=b+c(s)p`$. By Euler’s identity,

```math
\varphi(0)+s\langle b,v\rangle=\varphi(sv)=\langle\nabla G(p+sv),p+sv\rangle=c(s)+s\langle b,v\rangle ,
```

so $`c(s)=\varphi(0)`$ for all $`s`$. Hence $`\nabla G`$ is constant on the open half of the great circle through $`p`$ and $`v`$ with centre $`p`$. The function $`g`$ is odd, so $`G`$ is odd and $`\nabla G`$ is even. By this and by continuity $`\nabla G`$ is constant on the whole great circle. ∎

Let $`N`$ be the closed set of all $`p\in S^2`$ such that $`\nabla G`$ is not constant near $`p`$. Suppose that $`N`$ is not empty. Any two great circles meet, so by (6) $`\nabla G`$ has the same value $`c`$ at all points of $`N`$. On each component of $`S^2\setminus N`$ the map $`\nabla G`$ is constant. The boundary of the component is a nonempty subset of $`N`$, so this constant is $`c`$. Then $`\nabla G`$ is constant on $`S^2`$, a contradiction. So $`N`$ is empty and $`\nabla G`$ is constant on the connected set $`S^2`$. As in Section 5, $`K_1`$ is a translate of $`K_0`$. ∎

## 7. Remarks

1. The proof of Theorem 1 uses $`d\ge3`$ only for the set $`U`$ in Section 2. In the plane the conclusion is false, by Kallay’s theorem.
2. [Bárány and Schneider](https://arxiv.org/pdf/1404.7019) proved that for a typical body of constant width one, in the sense of Baire category, almost every $`R_K(u)`$ is the identity or has the eigenvalue 0 (their Theorem 1.1). So for $`d=3`$ typical bodies satisfy Hynd’s condition. By Theorem 2 they are extreme. The bodies of Theorem 1 are typical only in the smaller space $`V`$.
3. Hynd proved that $`K`$ is not extreme if the eigenvalues of $`R_K`$ lie in $`[\delta,1-\delta]`$ almost everywhere on a nonempty open set, for some $`\delta>0`$. The set $`A`$ of Theorem 1 has no interior.

## Sources

- R. Hynd, On extreme constant width bodies in $`\mathbb R^3`$, Discrete & Computational Geometry 76 (2026), 838–865, [arXiv:2501.16940](https://arxiv.org/abs/2501.16940). The conjecture is in Sections 1 and 6, and the statement in Remark 3 is Proposition 6.3.
- M. Kallay, *Reconstruction of a plane convex body from the curvature of its boundary*, Israel Journal of Mathematics 17 (1974), 149–161, cited by Hynd for the planar theorem.
- I. Bárány and R. Schneider, *Typical curvature behaviour of bodies of constant width*, Advances in Mathematics 272 (2015), 308–329.
- M. R. Pakzad, *On the Sobolev space of isometric immersions*, Journal of Differential Geometry 66 (2004), 47–69.
- Z. Liu and M. R. Pakzad, *Rigidity and regularity of codimension-one Sobolev isometric immersions*, [arXiv:1302.0075](https://arxiv.org/abs/1302.0075).
