# Proof: symmetric bodies in dimension 3 whose capability is greater than 3

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

A *symmetric body* is a convex body $`M\subset\mathbb R^n`$ with $`M=-M`$ and nonempty interior. For a convex body $`C\subset\mathbb R^n`$ let $`d^{\mathrm{ctr}}(C,M)`$ be the least $`\lambda`$ for which an affine image $`C'`$ of $`C`$ satisfies

```math
M\subset C'\subset\lambda M .
```

By compactness the least value is attained. Lassak's *capability* of $`M`$ is $`\xi_M=\sup_Cd^{\mathrm{ctr}}(C,M)`$. We write $`T`$ for a simplex. See [Definition 5](https://arxiv.org/pdf/2611.21947v1.pdf#page=29) and [Section 5](https://arxiv.org/pdf/2611.21947v1.pdf#page=33) of the survey of Lassak and Szarek. Problem 15 there asks whether $`\xi_M=3`$ for every symmetric body $`M`$ in $`\mathbb R^3`$.

**Theorem 1.** The symmetric body

```math
M=\{(x,y,z)\in\mathbb R^3:\ x^4+y^4+z^4+(2x+3y+4z)^4\le1\}
```

satisfies $`d^{\mathrm{ctr}}(T,M)\gt3`$. Hence $`\xi_M\gt3`$, and the answer to Problem 15 is no.

**Theorem 2.** Let $`n\ge2`$. Every symmetric body in $`\mathbb R^n`$ can be approximated arbitrarily well by symmetric bodies $`M`$ with $`d^{\mathrm{ctr}}(T,M)\gt n`$.

**Theorem 3.** Let $`n\ge3`$. Then $`d^{\mathrm{ctr}}(C,M)\lt2n-1`$ for every convex body $`C`$ and every symmetric body $`M`$ in $`\mathbb R^n`$.

Let $`\kappa_n`$ be the maximum of $`d^{\mathrm{ctr}}(C,M)`$ over all pairs in dimension $`n`$. Lassak proved $`\kappa_2=\sqrt2+1`$ and $`\kappa_n\le2n-1`$.

**Corollary 4.** $`n\lt\kappa_n\lt2n-1`$ for every $`n\ge3`$.

This answers the second sentence of [Problem 14](https://arxiv.org/pdf/2611.21947v1.pdf#page=33). We do not determine $`\kappa_n`$, and the proof of the upper bound gives no explicit number.

## 1. Simplices with ratio n

**Lemma 5.** Let $`M`$ be a symmetric body in $`\mathbb R^n`$ with norm $`\|\cdot\|`$. Then $`d^{\mathrm{ctr}}(T,M)\ge n`$. If equality holds, there are vectors $`v_0,\dots,v_n`$ that span $`\mathbb R^n`$ and linear functionals $`u_0,\dots,u_n`$ such that

```math
\sum_jv_j=0,\qquad \|v_j\|=1,\qquad u_j\le1\text{ on }M,\qquad u_j(v_j)=1,\qquad u_j(v_i)=-\tfrac1n\quad(i\ne j).
```

*Proof.* Let $`\lambda=d^{\mathrm{ctr}}(T,M)`$. After scaling there is a simplex $`S`$ with $`S\subset M\subset\lambda S`$. Let $`v_j`$ be its vertices and let $`f_j(z)=\beta_j+y_j(z)`$ be its barycentric coordinates, where $`y_j`$ is linear. Then $`y_j(v_j)=1-\beta_j`$. For $`z\in M`$ the point $`z/\lambda`$ is in $`S`$, so $`\beta_j+\frac1\lambda y_j(z)\ge0`$. As $`M`$ is symmetric, this gives

```math
y_j\le\lambda\beta_j\ \text{ on }M. \tag{1}
```

For $`z=v_j`$ we get $`1-\beta_j\le\lambda\beta_j`$, so $`\beta_j\ge\frac1{\lambda+1}`$. The sum of the $`n+1`$ numbers $`\beta_j`$ is 1. So $`\lambda\ge n`$. If $`\lambda=n`$, then all $`\beta_j`$ are equal to $`\frac1{n+1}`$, and $`\sum_jv_j=(n+1)\sum_jf_j(0)v_j=0`$. Put $`u_j=\frac{n+1}ny_j`$. By (1) $`u_j\le1`$ on $`M`$. Also $`u_j(v_j)=\frac{n+1}n\bigl(1-\frac1{n+1}\bigr)=1`$, and $`u_j(v_i)=-\frac{n+1}n\cdot\frac1{n+1}=-\frac1n`$ for $`i\ne j`$. Since $`v_j\in M`$ and $`u_j(v_j)=1`$, we have $`\|v_j\|=1`$. ∎

**Lemma 6.** Suppose in addition that $`m\ge2`$ and that $`P=\|\cdot\|^m`$ is differentiable. If $`d^{\mathrm{ctr}}(T,M)=n`$, then the vectors of Lemma 5 satisfy $`P(v_j)=1`$ and $`\nabla P(v_j)=m\,u_j`$ for all $`j`$.

*Proof.* The function $`t\mapsto P(v_j+tw)-u_j(v_j+tw)^m`$ is nonnegative for small $`|t|`$, because $`0\lt u_j(z)\le\|z\|`$ near $`v_j`$. It is 0 for $`t=0`$. So its derivative at 0 vanishes for every $`w`$. ∎

## 2. Quartic norms in dimension 3

We call a function on $`\mathbb R^3`$ *even in suitable coordinates* if there are linear coordinates $`X_1,X_2,X_3`$ such that it does not change when the sign of one of the $`X_i`$ is changed.

**Proposition 7.** Let $`\|\cdot\|`$ be a norm on $`\mathbb R^3`$ such that $`P=\|\cdot\|^4`$ is a polynomial, and let $`M`$ be its unit ball. Then $`d^{\mathrm{ctr}}(T,M)=3`$ if and only if $`P`$ is even in suitable coordinates.

*Proof.* Assume $`d^{\mathrm{ctr}}(T,M)=3`$. Let $`v_j,u_j`$ be as in Lemma 5. The only linear relation of the $`v_j`$, up to a factor, is $`\sum_jv_j=0`$. So we can choose linear coordinates in which they are the four points

```math
s_0=(1,1,1),\quad s_1=(1,-1,-1),\quad s_2=(-1,1,-1),\quad s_3=(-1,-1,1).
```

In these coordinates $`u_j(z)=\frac13\langle s_j,z\rangle`$, since this functional has the correct values at the four points. Let $`E(z)=\frac19(z_1^2+z_2^2+z_3^2)^2`$. Then $`E(s_j)=1`$ and $`\nabla E(s_j)=\frac43s_j`$. By Lemma 6, $`P(s_j)=1`$ and $`\nabla P(s_j)=\frac43s_j`$. So the quartic form $`H=P-E`$ vanishes at $`s_0,\dots,s_3`$ together with its gradient. Write

```math
H=H_0+z_2z_3A_1+z_3z_1A_2+z_1z_2A_3,
```

where $`H_0`$ contains the monomials that are even in every variable, and each $`A_i`$ is a linear combination of $`z_1^2,z_2^2,z_3^2`$. The four sign changes with an even number of minus signs permute the points $`s_j`$. Therefore every form that arises from $`H`$ by such a sign change vanishes at the $`s_j`$ together with its gradient. The four summands are linear combinations of these forms, because they belong to different characters of the group. So each summand has the same property. Let $`A_3=\alpha z_1^2+\beta z_2^2+\gamma z_3^2`$. The value of $`z_1z_2A_3`$ at $`s_0`$ is $`\alpha+\beta+\gamma=0`$. Its derivative with respect to $`z_1`$ at $`s_0`$ is $`(\alpha+\beta+\gamma)+2\alpha=0`$. In the same way $`\beta=0`$ and $`\gamma=0`$. So $`A_3=0`$, and similarly $`A_1=A_2=0`$. Hence $`H=H_0`$, and $`P=E+H_0`$ is even in the coordinates $`z_i`$.

Conversely, let $`P`$ be even in the coordinates $`X_i`$. Then $`M`$ is invariant under the sign changes of these coordinates. Let $`(a,b,c)`$ be a point of $`M`$ where the product $`X_1X_2X_3`$ is largest, with $`a,b,c\gt0`$. The convex set $`\{X_i\gt0,\ X_1X_2X_3\gt abc\}`$ does not meet $`M`$. A plane that separates the two sets passes through $`(a,b,c)`$ and is the tangent plane of the surface $`X_1X_2X_3=abc`$. So $`\frac{X_1}a+\frac{X_2}b+\frac{X_3}c\le3`$ on $`M`$, and by the symmetry

```math
\tfrac{|X_1|}a+\tfrac{|X_2|}b+\tfrac{|X_3|}c\le3\ \text{ on }M .
```

Let $`S`$ be the simplex whose vertices are the points $`s_j`$ after multiplication of the coordinates by $`a,b,c`$. Its vertices are in $`M`$. Its barycentric coordinates are $`\frac14\bigl(1+\langle s_j,(\frac{X_1}a,\frac{X_2}b,\frac{X_3}c)\rangle\bigr)`$, and they are nonnegative on $`\frac13M`$. So $`S\subset M\subset3S`$. ∎

*Proof of Theorem 1.* Let $`\ell_1=x`$, $`\ell_2=y`$, $`\ell_3=z`$, $`\ell_4=2x+3y+4z`$ and $`P=\sum_k\ell_k^4`$. The function $`P^{1/4}`$ is a norm, because it is the $`\ell_4`$ norm of the vector $`(\ell_1,\dots,\ell_4)`$. Suppose that $`d^{\mathrm{ctr}}(T,M)=3`$. By Proposition 7 there is a linear map $`R\ne\pm1`$, namely the sign change of one suitable coordinate, with $`P\circ R=P`$. Put $`m_k=\ell_k\circ R`$. Then $`\sum_km_k^4=\sum_k\ell_k^4`$. We show that $`R=\pm1`$, which is a contradiction.

*Step 1: every $`m_k`$ is $`\pm\ell_i`$ for some $`i`$, and different $`k`$ give different $`i`$.* Any three of the forms $`\ell_1,\dots,\ell_4`$ are linearly independent. For a quadratic form $`q`$ on the dual space let $`q(\partial)`$ be the corresponding second order differential operator. Then $`q(\partial)\ell^4=12\,q(\ell)\,\ell^2`$ for every linear form $`\ell`$, so

```math
\sum_kq(\ell_k)\,\ell_k^2=\tfrac1{12}q(\partial)P=\sum_kq(m_k)\,m_k^2. \tag{2}
```

The squares $`\ell_1^2,\dots,\ell_4^2`$ are linearly independent, because $`\ell_4^2`$ contains the monomial $`xy`$. The same holds for $`m_1^2,\dots,m_4^2`$. By (2) a quadratic form $`q`$ vanishes at all $`\ell_k`$ if and only if it vanishes at all $`m_k`$. In the projective plane of linear forms, the only common zeros of all conics through the four points $`[\ell_1],\dots,[\ell_4]`$ are these four points. Indeed the line pairs $`\overline{\ell_1\ell_2}\cup\overline{\ell_3\ell_4}`$ and $`\overline{\ell_1\ell_3}\cup\overline{\ell_2\ell_4}`$ are such conics, and as no three of the points are on a line, the two line pairs meet only in the four points. So $`m_k=c_k\ell_{\pi(k)}`$ with a map $`\pi`$ of $`\{1,2,3,4\}`$ to itself and numbers $`c_k\ne0`$. Since $`R`$ is invertible, no two of the $`m_k`$ are proportional, and $`\pi`$ is a permutation. The fourth powers $`\ell_1^4,\dots,\ell_4^4`$ are linearly independent for the same reason as the squares. So $`c_k^4=1`$ and $`c_k=\pm1`$.

*Step 2: $`\pi`$ is the identity and all $`c_k`$ are equal.* Let $`(w_1,w_2,w_3,w_4)=(2,3,4,-1)`$. Up to a factor, $`\sum_kw_k\ell_k=0`$ is the only linear relation of the $`\ell_k`$. We also have $`0=\sum_kw_km_k=\sum_kw_kc_k\ell_{\pi(k)}`$. So there is a number $`\tau`$ with $`w_kc_k=\tau w_{\pi(k)}`$ for all $`k`$. The product over all $`k`$ gives $`|\tau|=1`$. So $`|w_k|=|w_{\pi(k)}|`$. The numbers $`|w_k|`$ are different. Therefore $`\pi`$ is the identity and $`c_k=\tau`$ for all $`k`$. This means $`R=\pm1`$. ∎

## 3. Generic bodies

**Lemma 8.** Let $`n\ge2`$ and $`m=2n+2`$, and let $`v_0,\dots,v_n\in\mathbb R^n`$ be vectors no two of which are proportional. For all linear functionals $`g_0,\dots,g_n`$ there is a homogeneous polynomial $`p`$ of degree $`m`$ with $`\nabla p(v_j)=g_j`$ for all $`j`$.

*Proof.* It is enough to consider the case in which only one $`g_j`$ is not 0. For $`i\ne j`$ let $`\ell_i`$ be a linear form with $`\ell_i(v_i)=0`$ and $`\ell_i(v_j)=1`$. Let $`\ell'`$ be a linear form with $`\ell'(v_j)=1`$. For a linear form $`\ell`$ put

```math
p=\ell\,\ell'\prod_{i\ne j}\ell_i^2 .
```

This has degree $`2n+2`$, and its gradient vanishes at $`v_i`$ for $`i\ne j`$. We have $`\nabla p(v_j)=\ell+\ell(v_j)\,c`$ with $`c=\ell'+2\sum_{i\ne j}\ell_i`$. The linear map $`\ell\mapsto\ell+\ell(v_j)\,c`$ is injective. To see this, let $`\ell+\ell(v_j)\,c=0`$ and evaluate at $`v_j`$. As $`c(v_j)=2n+1`$, this gives $`(2n+2)\,\ell(v_j)=0`$, so $`\ell=0`$. Therefore the map is surjective. ∎

*Proof of Theorem 2.* Let $`M_0`$ be a symmetric body. We first replace it by a close body whose norm $`N`$ is of class $`C^\infty`$ outside 0 and for which $`N^2`$ has a positive definite second derivative outside 0. For this we average the norm of $`M_0`$ over rotations close to the identity with a smooth density. The result is a norm $`N_1`$ that is smooth outside 0. Then we take $`N=(N_1^2+\delta|\cdot|^2)^{1/2}`$ with a small $`\delta\gt0`$.

Let $`m=2n+2`$, and let $`\mathcal P`$ be the vector space of homogeneous polynomials of degree $`m`$. The second derivative of $`N^m=(N^2)^{n+1}`$ is positive definite outside 0. By homogeneity and compactness of the sphere there is a ball $`\mathcal U\subset\mathcal P`$ with centre 0 such that for $`p\in\mathcal U`$ the function $`G_p=N^m+p`$ is positive outside 0 and has a positive definite second derivative there. Then $`G_p`$ is convex, so $`M_p=\{G_p\le1\}`$ is a symmetric body, and $`G_p=\|\cdot\|_{M_p}^m`$. If $`p`$ is small, then $`M_p`$ is close to the unit ball of $`N`$. We show that $`d^{\mathrm{ctr}}(T,M_p)\gt n`$ for almost every $`p\in\mathcal U`$ in the sense of Lebesgue measure.

Let $`\mathcal V`$ be the open set of all bases $`v=(v_1,\dots,v_n)`$ of $`\mathbb R^n`$. For $`v\in\mathcal V`$ let $`v_0=-(v_1+\dots+v_n)`$, and let $`u_j`$ ($`0\le j\le n`$) be the linear functional with $`u_j(v_j)=1`$ and $`u_j(v_i)=-\frac1n`$ for $`i\ne j`$. It exists because these $`n+1`$ values have sum 0, and it depends smoothly on $`v`$. Consider the smooth map

```math
\Phi:\mathcal V\times\mathcal U\to\bigl((\mathbb R^n)^*\bigr)^{n+1},\qquad\Phi(v,p)=\bigl(\nabla G_p(v_j)-m\,u_j\bigr)_{0\le j\le n}.
```

Any $`n`$ of the vectors $`v_0,\dots,v_n`$ are linearly independent, and $`n\ge2`$. So no two of them are proportional. By Lemma 8 the derivative of $`\Phi`$ in the direction of $`\mathcal P`$ is surjective at every point. So $`\mathcal Z=\Phi^{-1}(0)`$ is empty or a manifold of dimension

```math
n^2+\dim\mathcal P-n(n+1)=\dim\mathcal P-n .
```

Its image under the projection to $`\mathcal U`$ has measure 0, because the dimension of $`\mathcal Z`$ is smaller than that of $`\mathcal U`$. If $`d^{\mathrm{ctr}}(T,M_p)=n`$, then Lemmas 5 and 6 give a point $`v`$ with $`\Phi(v,p)=0`$. So this happens only for $`p`$ in a set of measure 0. For all other $`p`$ Lemma 5 gives $`d^{\mathrm{ctr}}(T,M_p)\gt n`$. ∎

## 4. The upper bound

Let $`n\ge3`$, let $`C`$ be a convex body and $`M_1`$ a symmetric body in $`\mathbb R^n`$. Among all affine images of $`M_1`$ in $`C`$ choose one of largest volume. We move its centre to 0 and call it $`M`$. So $`M=-M\subset C`$. Let $`\|\cdot\|`$ be the norm with unit ball $`M`$. We call a pair $`(x,y)`$ a *contact pair* if $`x\in M`$ and $`y`$ is a linear functional with $`y\le1`$ on $`C`$ and $`y(x)=1`$. The contact pairs form a compact set $`\mathcal K`$. For a contact pair, $`y\le1`$ on $`M`$ and therefore $`|y|\le1`$ on $`M`$. Let $`\rho=\max_{z\in C}\|z\|`$. We call a pair $`(z,f)`$ a *far pair* if $`z\in C`$ and $`f`$ is a linear functional with $`f\le1`$ on $`M`$ and $`f(z)=\rho`$.

**Lemma 9.** Let $`A`$ be a linear map of $`\mathbb R^n`$, $`b\in\mathbb R^n`$ and $`s\in\mathbb R`$, and put $`\varphi_\varepsilon(v)=v+\varepsilon(Av+b-sv)`$.

1. If $`y(Ax+b)\lt s`$ for all contact pairs $`(x,y)`$, then $`\varphi_\varepsilon(M)\subset C`$ for all small $`\varepsilon\gt0`$.
2. If in addition $`f(Az+b)\gt\rho s`$ for all far pairs $`(z,f)`$, then $`d^{\mathrm{ctr}}(C,M)\lt\rho`$.

*Proof.* (1) The set $`C^\circ`$ of all linear functionals $`y`$ with $`y\le1`$ on $`C`$ is compact, and $`C=\{v:y(v)\le1\text{ for all }y\in C^\circ\}`$, because 0 is an interior point of $`C`$. Suppose that there are $`\varepsilon_k\to0`$, $`x_k\in M`$ and $`y_k\in C^\circ`$ with $`y_k(\varphi_{\varepsilon_k}(x_k))\gt1`$. After passing to a subsequence, $`x_k\to x`$ and $`y_k\to y`$. Then $`y(x)\ge1`$, so $`(x,y)`$ is a contact pair. As $`y_k(x_k)\le1`$, we have $`y_k(Ax_k+b-sx_k)\gt0`$, and in the limit $`y(Ax+b)\ge s`$. This is a contradiction.

(2) Let $`B_\varepsilon=1+\varepsilon(A-s)`$, so that $`\varphi_\varepsilon(v)=B_\varepsilon v+\varepsilon b`$. By (1) $`M\subset B_\varepsilon^{-1}(C-\varepsilon b)`$ for small $`\varepsilon`$. We claim that $`\|B_\varepsilon^{-1}(z-\varepsilon b)\|\lt\rho`$ for all $`z\in C`$ if $`\varepsilon`$ is small. Otherwise there are $`\varepsilon_k\to0`$, $`z_k\in C`$ and functionals $`f_k\le1`$ on $`M`$ with $`f_k(B_{\varepsilon_k}^{-1}(z_k-\varepsilon_kb))\ge\rho`$. After passing to a subsequence, $`(z_k,f_k)`$ converges to a far pair $`(z,f)`$. We have $`B_\varepsilon^{-1}(v-\varepsilon b)=v-\varepsilon(Av-sv+b)+O(\varepsilon^2)`$ uniformly on $`C`$, and $`f_k(z_k)\le\rho`$. So $`f(Az-sz+b)\le0`$, that is, $`f(Az+b)\le\rho s`$. This is a contradiction. ∎

**Lemma 10.** There are contact pairs $`(x_i,y_i)`$ and numbers $`\lambda_i\gt0`$, $`1\le i\le k`$, with

```math
\sum_i\lambda_i=n,\qquad\sum_i\lambda_iy_i=0,\qquad v=\sum_i\lambda_iy_i(v)\,x_i\quad(v\in\mathbb R^n). \tag{3}
```

*Proof.* This is known. We include the short proof. Consider pairs $`(A,b)`$ as in Lemma 9 and the linear functionals $`\Lambda_{x,y}(A,b)=y(Ax+b)`$ for contact pairs $`(x,y)`$. Suppose that the functional $`(A,b)\mapsto\frac1n\mathop{\mathrm{tr}}A`$ is not in their convex hull, which is compact. Then there are $`(A,b)`$ and $`s`$ with $`y(Ax+b)\lt s\lt\frac1n\mathop{\mathrm{tr}}A`$ for all contact pairs. By Lemma 9 $`\varphi_\varepsilon(M)\subset C`$ for small $`\varepsilon\gt0`$. The volume of $`\varphi_\varepsilon(M)`$ is the volume of $`M`$ times $`1+\varepsilon(\mathop{\mathrm{tr}}A-ns)+O(\varepsilon^2)`$. This contradicts the choice of $`M`$. So $`\mathop{\mathrm{tr}}A=\sum_i\lambda_iy_i(Ax_i+b)`$ for all $`(A,b)`$ with some contact pairs and $`\lambda_i\gt0`$, $`\sum_i\lambda_i=n`$. The case $`A=0`$ gives the second equation of (3), and maps $`A`$ of rank 1 give the third. ∎

**Lemma 11.** We have $`\rho\le2n-1`$. Suppose that $`\rho=2n-1`$ and that $`(z,f)`$ is a far pair. Let $`I=\{i:y_i=-f\}`$. Then $`\sum_{i\in I}\lambda_i=\frac12`$, and

- $`f(x_i)=-1`$ and $`y_i(z)=-(2n-1)`$ for $`i\in I`$,
- $`f(x_i)=1`$ and $`y_i(z)=1`$ for $`i\notin I`$.

*Proof.* Let $`(z,f)`$ be a far pair, let $`e=z/\rho\in M`$ and $`w=\sum_i\lambda_ix_i`$. Then $`f(e)=1`$. We use (3), the inequalities $`y_i(z)\le1`$ and $`y_i(-e)\le1`$, and $`|f(x_i)|\le1`$. First,

```math
\rho=f(z)=\sum_i\lambda_iy_i(z)f(x_i)=\sum_i\lambda_iy_i(z)\bigl(1+f(x_i)\bigr)\le\sum_i\lambda_i\bigl(1+f(x_i)\bigr)=n+f(w). \tag{4}
```

Second,

```math
1=-f(-e)=\sum_i\lambda_iy_i(-e)\bigl(1-f(x_i)\bigr)\le\sum_i\lambda_i\bigl(1-f(x_i)\bigr)=n-f(w). \tag{5}
```

So $`\rho\le2n-1`$. Now let $`\rho=2n-1`$. Then (4) and (5) are equalities, and $`f(w)=n-1`$. So $`y_i(z)=1`$ if $`f(x_i)\gt-1`$, and $`y_i(-e)=1`$, that is $`y_i(z)=-(2n-1)`$, if $`f(x_i)\lt1`$. Both cannot happen for the same $`i`$. So $`f(x_i)=\pm1`$ for all $`i`$. Let $`I'=\{i:f(x_i)=-1\}`$. From $`\sum_i\lambda_i=n`$ and $`\sum_i\lambda_if(x_i)=n-1`$ we get $`\sum_{i\in I'}\lambda_i=\frac12`$. It remains to show $`I'=I`$. If $`y_i=-f`$, then $`f(x_i)=-y_i(x_i)=-1`$, so $`I\subset I'`$. By (3)

```math
f=\sum_i\lambda_if(x_i)\,y_i=\sum_{i\notin I'}\lambda_iy_i-\sum_{i\in I'}\lambda_iy_i=-\sum_{i\in I'}2\lambda_iy_i .
```

So $`-f`$ is a convex combination of the $`y_i`$ with $`i\in I'`$, with positive coefficients $`2\lambda_i`$. For every $`k`$ the number $`-f(x_k)`$ is $`1`$ or $`-1`$, and all $`y_i(x_k)`$ are in $`[-1,1]`$. Hence $`y_i(x_k)=-f(x_k)`$ for all $`i\in I'`$ and all $`k`$. By (3) the $`x_k`$ span $`\mathbb R^n`$, so $`y_i=-f`$ for $`i\in I'`$. ∎

*Proof of Theorem 3.* If $`\rho\lt2n-1`$, then $`d^{\mathrm{ctr}}(C,M_1)\le\rho\lt2n-1`$. So let $`\rho=2n-1`$. By Lemma 11 and (3) the functional $`f`$ of a far pair determines the numbers $`y_i(z)`$ and therefore $`z`$. Also every such $`f`$ is one of the finitely many functionals $`-y_i`$. So there are only finitely many far pairs $`(z_1,f_1),\dots,(z_m,f_m)`$, the $`f_a`$ are different, and $`m\ge1`$. Let $`I_a`$ be the set $`I`$ of Lemma 11 for $`f_a`$. For $`a\ne b`$ the sets $`I_a`$ and $`I_b`$ are disjoint. The last formula in the proof of Lemma 11 gives

```math
f_b(z_a)=-\sum_{i\in I_b}2\lambda_iy_i(z_a)=-\sum_{i\in I_b}2\lambda_i=-1\qquad(a\ne b). \tag{6}
```

So the matrix $`(f_b(z_a))`$ is $`2n`$ times the identity matrix minus the matrix with all entries 1. Its eigenvalues are $`2n`$ and $`2n-m`$, where $`2n`$ has multiplicity $`m-1`$. Its rank is at most $`n`$. As $`m-1\le n\lt2n-1`$, we have $`m\lt2n`$, so the rank is $`m`$ and $`m\le n`$.

*Case $`m\lt n`$.* Let $`Av=\sum_af_a(v)z_a`$ and $`b=\sum_az_a`$. Then $`Av+b=\sum_a(1+f_a(v))z_a`$. For a far pair, (6) gives

```math
f_a(Az_a+b)=(1+2n-1)\,f_a(z_a)=2n(2n-1).
```

For a contact pair $`(x,y)`$ we have $`1+f_a(x)\in[0,2]`$ and $`y(z_a)\le1`$. So $`y(Ax+b)\le2m\lt2n`$. By Lemma 9 with a number $`s`$ between $`2m`$ and $`2n`$, $`d^{\mathrm{ctr}}(C,M)\lt2n-1`$.

*Case $`m=n`$.* The matrix in (6) is invertible, so $`f_1,\dots,f_n`$ is a basis of the dual space. We use the coordinates $`t_a=f_a(v)`$ and write $`e_a`$ for the unit vectors and $`p=(1,\dots,1)`$. As $`|f_a|\le1`$ on $`M`$, we have $`M\subset Q:=[-1,1]^n`$. By (6) $`z_a=2n\,e_a-p`$. The sets $`I_1,\dots,I_n`$ have total weight $`\frac n2\lt n`$. So there is an index $`i`$ outside all of them. By Lemma 11 $`f_a(x_i)=1`$ and $`y_i(z_a)=1`$ for all $`a`$. This means $`x_i=p`$ and $`y_i(t)=\frac1n\sum_at_a`$. So $`p\in M`$ and $`C\subset\{\sum_at_a\le n\}`$. For $`i\in I_a`$ we have $`y_i=-f_a`$, so $`C\subset\{t_a\ge-1\}`$. The vector $`x_i`$ has the coordinates $`f_a(x_i)=-1`$ and $`f_b(x_i)=1`$ for $`b\ne a`$, so $`p-2e_a\in M`$. The simplex $`\{t_a\ge-1\text{ for all }a,\ \sum_at_a\le n\}`$ has the vertices $`-p`$ and $`z_1,\dots,z_n`$. All of them are in $`C`$. So $`C`$ is this simplex.

It remains to find a better position of a simplex for this $`M`$, which satisfies $`\{p,\,2e_1-p,\dots,2e_n-p\}\subset M\subset Q`$. Let $`S`$ be the simplex with the vertices $`p,2e_1-p,\dots,2e_n-p`$. With $`\sigma=\sum_at_a`$ its barycentric coordinates are

```math
c_a(t)=\frac12\Bigl(t_a+\frac{1-\sigma}{n-1}\Bigr)\quad(1\le a\le n),\qquad c_0(t)=\frac{n-2+\sigma}{2(n-1)} .
```

Indeed their sum is $`\frac12\bigl(\sigma+\frac{n-n\sigma}{n-1}\bigr)+\frac{n-2+\sigma}{2(n-1)}=1`$, and the coordinate $`a`$ of $`c_0p+\sum_bc_b(2e_b-p)=(2c_0-1)p+2\sum_bc_be_b`$ is $`\frac{\sigma-1}{n-1}+t_a+\frac{1-\sigma}{n-1}=t_a`$. On $`Q`$ the linear part of $`c_a`$ is at least

```math
-\frac12\Bigl(1-\frac1{n-1}+\frac{n-1}{n-1}\Bigr)=-\frac{2n-3}{2(n-1)},
```

and $`c_a(0)=\frac1{2(n-1)}`$. The linear part of $`c_0`$ is at least $`-\frac n{2(n-1)}`$, and $`c_0(0)=\frac{n-2}{2(n-1)}`$. We have $`(n-2)(2n-3)-n=2(n-1)(n-3)\ge0`$. So all barycentric coordinates are nonnegative on $`\frac1{2n-3}Q`$. Hence $`S\subset M\subset Q\subset(2n-3)S`$. The simplex $`C'=(2n-3)S`$ is an affine image of $`C`$ and satisfies $`M\subset C'\subset(2n-3)M`$. So $`d^{\mathrm{ctr}}(C,M)\le2n-3`$. ∎

*Proof of Corollary 4.* We first note that $`\kappa_n`$ is a maximum. The number $`d^{\mathrm{ctr}}(C,M)`$ does not change if we apply an affine map to $`C`$ and a linear map to $`M`$. So we may assume $`M\subset C\subset(2n-1)M`$, and by John's theorem $`B\subset M\subset\sqrt n\,B`$ for the Euclidean unit ball $`B`$. These pairs form a compact set for the Hausdorff metric. On this set $`d^{\mathrm{ctr}}`$ is continuous. For if $`M\subset a(C)\subset\lambda M`$ for an affine map $`a`$ and $`\lambda\le2n-1`$, then the linear part of $`a`$ is bounded, because $`B\subset C`$ and $`a(C)\subset(2n-1)\sqrt nB`$. If $`(C',M')`$ is close to $`(C,M)`$, then $`a(C')`$ is close to $`a(C)`$, uniformly in $`a`$, and it follows that $`(1-\delta)M'\subset a(C')\subset(\lambda+\delta)M'`$ with a small $`\delta`$. So $`d^{\mathrm{ctr}}(C',M')\le\frac{\lambda+\delta}{1-\delta}`$, and the roles of the pairs can be exchanged.

Theorem 3 now gives $`\kappa_n\lt2n-1`$, and Theorem 2 gives $`\kappa_n\gt n`$. ∎

## 5. Remarks

- *Many bodies do have ratio 3.* The second part of the proof of Proposition 7 uses only that $`M`$ is invariant under the sign changes of three coordinates. So $`d^{\mathrm{ctr}}(T,M)=3`$ for all these bodies in $`\mathbb R^3`$, for example for cubes, octahedra, ellipsoids and all bodies of revolution.
- *The set of exceptions is large.* By the continuity in the proof of Corollary 4, the symmetric bodies with $`d^{\mathrm{ctr}}(T,M)=n`$ form a closed set. By Theorem 2 this set has no interior point. So $`\xi_M\gt3`$ holds for all $`M`$ in an open dense set of symmetric bodies in $`\mathbb R^3`$.
- *Size of the effect.* Numerical minimization gives $`d^{\mathrm{ctr}}(T,M)\approx3.006`$ for the body in Theorem 1. For some random polytopes with 10 vertices it gives about $`3.15`$. These numbers are not proved and are not used here.
- *What remains open.* We do not know $`\kappa_n`$ for any $`n\ge3`$, nor whether $`\kappa_n/n`$ tends to 1.
