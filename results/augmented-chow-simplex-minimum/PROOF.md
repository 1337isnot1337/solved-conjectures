# The simplex minimises the augmented Chow γ-coefficients of polytopes

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 0. Statement

For an $`n`$-dimensional convex polytope $`P`$ let $`\Phi_P`$ be its $`\mathbf{cd}`$-index, a polynomial of degree $`n`$ in the noncommuting letters $`c`$ (degree 1) and $`d`$ (degree 2). Letters on the left belong to faces of low dimension. So the coefficient of $`dc^{n-2}`$ is $`f_0(P)-2`$. Let $`\langle\cdot,\cdot\rangle`$ be the pairing for which the words in $`c,d`$ are orthonormal. For $`0\le m\le k/2`$ let $`g_m^k`$ be the $`\mathbf{cd}`$-polynomial of degree $`k`$ with $`\langle g_m^k,\Phi_Q\rangle=g_m(Q)`$, the $`m`$-th toric $`g`$-number, for all $`k`$-polytopes $`Q`$. Let $`\Delta^n`$ be the $`n`$-simplex.

**Theorem A.** Let $`P`$ be an $`n`$-polytope, $`w`$ a word of degree at most $`n`$, $`k=n-|w|`$ and $`0\le m\le k/2`$. Then

```math
\langle g_m^k\,w,\Phi_P\rangle\ \ge\ \langle g_m^k\,w,\Phi_{\Delta^n}\rangle .
```

For every vertex $`V`$ of $`P`$ the pyramid over the vertex figure $`P/V`$ lies in between:

```math
\langle g_m^k\,w,\Phi_P\rangle\ \ge\ \langle g_m^k\,w,\Phi_{\mathrm{Pyr}(P/V)}\rangle\ \ge\ \langle g_m^k\,w,\Phi_{\Delta^n}\rangle .
```

**Corollary B.** Among polytopes of any fixed dimension, the simplex minimises every coefficient of the $`\gamma`$-polynomials of the right and of the left augmented Chow polynomial.

Corollary B is the conjecture stated by Faustini, Ferroni and Piazza after Theorem 1.6 of [FFP](https://arxiv.org/abs/2609.22078).

The case $`m=0`$ of Theorem A, where $`g_0^k=c^k`$, is the theorem of Billera and Ehrenborg that the simplex minimises the $`\mathbf{cd}`$-index. For $`w=1`$ the theorem says $`g_m(P)\ge0`$, which is Karu's theorem.

**Results used.**

* [K1](https://doi.org/10.1007/s00222-004-0358-3) Karu: $`g_m(Q)\ge0`$ for every polytope $`Q`$.
* [K2](https://arxiv.org/abs/1710.06468) Karu, Theorem 1.1: the relative hard Lefschetz theorem for subdivisions of fans, rational or not.
* [BE](https://www.ms.uky.edu/~jrge/Papers/Monotone.pdf) Billera and Ehrenborg: Corollary 4.4 and Proposition 4.6 on vertex stars.
* [E](https://www.ms.uky.edu/~jrge/Papers/Lifting.pdf) Ehrenborg: the lifting theorem, Theorem 3.1, and statement (b) in its proof.
* [ER](https://doi.org/10.1023/A:1008614816374) Ehrenborg and Readdy: the coproduct and the pyramid formula.

**Notation.** Faces of $`P`$ include $`\emptyset`$ and $`P`$. For faces $`x\le y`$ let $`y/x`$ be the polytope with face lattice $`[x,y]`$. Its dimension is $`\dim y-\dim x-1`$, and $`y/y`$ is the empty polytope. Write $`\Phi(y/x)`$ for its $`\mathbf{cd}`$-index when $`x\lt y`$. The coproduct is given by $`\Delta c=2\cdot1\otimes1`$, $`\Delta d=c\otimes1+1\otimes c`$ and $`\Delta(uv)=\sum u_{(1)}\otimes u_{(2)}v+\sum uv_{(1)}\otimes v_{(2)}`$. It satisfies $`\Delta\Phi_P=\sum_{\emptyset\lt F\lt P}\Phi(F)\otimes\Phi(P/F)`$. Let $`G`$ and $`G^*`$ be the derivations with $`G(c)=G^*(c)=d`$, $`G(d)=cd`$ and $`G^*(d)=dc`$. Then $`\Phi_{\mathrm{Pyr}(P)}=\mathrm{Pyr}(\Phi_P)`$ with

```math
\mathrm{Pyr}(w)=wc+G(w)=cw+G^*(w).
```

An inequality between polynomials in $`t`$ is meant coefficient by coefficient.

## 1. The toric g-polynomial as a module map

Let $`M_p`$ be the space of real polynomials in $`t`$ of degree at most $`p/2`$. For a polynomial $`f`$ let $`[f]_p\in M_p`$ be the sum of its terms of degree at most $`p/2`$. Let $`c`$ and $`d`$ act from the right as maps $`M_p\to M_{p+1}`$ and $`M_p\to M_{p+2}`$:

```math
f\cdot c=[(1-t)f]_{p+1},\qquad
f\cdot d=\begin{cases}f_{p/2}\,t^{p/2+1}&p\text{ even},\\ 0&p\text{ odd}.\end{cases}
```

Only the top coefficient of $`(1-t)f`$ can be cut off, so

```math
f\cdot c=(1-t)f+f\cdot d. \tag{1.0}
```

For a word $`w`$ put $`\gamma(w)=1\cdot w\in M_{|w|}`$, starting from $`1\in M_0`$, and extend linearly. For $`a\in M_r`$ put $`\hat a=t^{r+1}a(1/t)`$. All its terms have degree at least $`r/2+1`$. If a polynomial $`B`$ satisfies $`t^{r+1}B(1/t)=-B`$, then $`B=[B]_r-\widehat{[B]_r}`$.

The toric polynomials are defined by $`g(\emptyset)=1`$ and, for $`\dim P=n`$,

```math
h(\partial P)=\sum_{F\lt P}g(F)(t-1)^{n-1-\dim F},\qquad g(P)=[(1-t)h(\partial P)]_n .
```

**Lemma 1.** $`g(P)=\gamma(\Phi_P)`$ for every polytope $`P`$, and

```math
(1-t)\,h(\partial P)=g(P)-\hat g(P). \tag{1.1}
```

*Proof.* Let $`\varepsilon(c^j)=1`$ and $`\varepsilon(w)=0`$ for words containing $`d`$. Then $`\varepsilon(\Phi_Q)=1`$ for all polytopes. For a word $`w`$ let

```math
h(w)=\varepsilon(w)(t-1)^{|w|}+\sum\gamma(w_{(1)})\,(t-1)^{|w_{(2)}|}\,\varepsilon(w_{(2)}).
```

If $`g(F)=\gamma(\Phi(F))`$ for all proper faces, then $`h(\Phi_P)=h(\partial P)`$. So by induction on the dimension it is enough to prove

```math
(1-t)h(w)=\gamma(w)-\hat\gamma(w) \tag{1.2}
```

for all words, where $`\hat\gamma(w)=\widehat{\gamma(w)}`$. For $`w=1`$ this is $`1-t=1-t`$. Let (1.2) hold for $`u`$ and let $`r=|u|`$. The coproduct gives

```math
h(uc)=(t-1)h(u)+2\gamma(u),\qquad h(ud)=\gamma(uc)-(1-t)\gamma(u)=\gamma(ud),
```

the last step by (1.0). Hence $`(1-t)h(uc)=(1-t)(\gamma(u)+\hat\gamma(u))`$. Call this $`B`$. Then $`t^{r+2}B(1/t)=-B`$ and $`[B]_{r+1}=[(1-t)\gamma(u)]_{r+1}=\gamma(uc)`$, because $`\hat\gamma(u)`$ has no terms of degree below $`r/2+1`$. This is (1.2) for $`uc`$. Finally $`\gamma(ud)`$ is zero or a multiple of $`t^{r/2+1}`$. So $`\hat\gamma(ud)=t\gamma(ud)`$, which is (1.2) for $`ud`$. ∎

The proof also gives, for every word $`u`$,

```math
\gamma(uc)=(1-t)\gamma(u)+\gamma(ud),\qquad
\hat\gamma(uc)=\gamma(ud)-(1-t)\hat\gamma(u),\qquad
\hat\gamma(ud)=t\,\gamma(ud). \tag{1.3}
```

Since $`\langle g_m^k,\Phi_Q\rangle`$ is the coefficient of $`t^m`$ in $`\gamma(\Phi_Q)`$, and $`\mathbf{cd}`$-indices of polytopes span all $`\mathbf{cd}`$-polynomials, $`\langle g_m^k,y\rangle`$ is the coefficient of $`t^m`$ in $`\gamma(y)`$ for every $`\mathbf{cd}`$-polynomial $`y`$ of degree $`k`$.

## 2. Two word identities

Fix $`p\ge0`$ and $`f\in M_p`$, and let $`\hat f=t^{p+1}f(1/t)`$. Let $`\ell_f=\sum_jf_j(t^j+t^{j+1}+\dots+t^{p-j})`$. Then $`t^p\ell_f(1/t)=\ell_f`$ and $`(1-t)\ell_f=f-\hat f`$. For a word $`w`$ define

```math
A(w)=[f\,\hat\gamma(w)]_{p+|w|+1},\qquad
Y(w)=f\cdot w+\sum A(w_{(1)})\cdot w_{(2)},\qquad
X(w)=f\cdot\mathrm{Pyr}(w)+\sum A(w_{(1)})\cdot\mathrm{Pyr}(w_{(2)}).
```

Here $`A(w_{(1)})`$ is an element of $`M_{p+|w_{(1)}|+1}`$. So $`Y(w)\in M_{p+|w|}`$ and $`X(w)\in M_{p+|w|+1}`$. If the dependence on $`f`$ matters, write $`Y_f`$.

**Lemma 2.** For every word $`w`$

```math
Y(w)=\bigl[\ell_f\,(\gamma(w)-\hat\gamma(w))\bigr]_{p+|w|}, \tag{2.1}
```

```math
X(w)=f\,\gamma(w)-A(w). \tag{2.2}
```

*Proof.* Induction on the number of letters. For $`w=1`$ the claims are $`f=[f-\hat f]_p`$ and $`[(1-t)f]_{p+1}=f-[tf]_{p+1}`$, both clear.

Let the claims hold for $`u`$. Put $`q=p+|u|`$, $`a=\gamma(u)`$, $`b=\gamma(ud)`$, $`K=f\hat a`$ and $`B=\ell_f(a-\hat a)`$. Then $`A(u)=[K]_{q+1}`$ and $`t^{q+1}B(1/t)=-B`$, so $`B=Y(u)-\widehat{Y(u)}`$. Let $`E=\kappa t^{q/2+1}`$ with $`\kappa`$ the coefficient of $`t^{q/2+1}`$ in $`K`$ if $`q`$ is even, and $`E=0`$ if $`q`$ is odd. We need two facts:

```math
Y(u)\cdot d=E,\qquad A(u)\cdot c=[(1-t)K]_{q+2}-E. \tag{2.3}
```

*First fact.* Let $`q`$ be even; for odd $`q`$ both sides are zero. We have $`(1-t)B=(f-\hat f)(a-\hat a)=fa+\hat f\hat a-K-\hat fa`$. Compare coefficients of $`t^{q/2+1}`$. The product $`fa`$ has degree at most $`q/2`$, and $`\hat f\hat a`$ has no terms below degree $`q/2+2`$. The polynomials $`K`$ and $`\hat fa`$ are exchanged by $`F\mapsto t^{q+2}F(1/t)`$, so both have coefficient $`\kappa`$. The right side gives $`-2\kappa`$. The left side gives $`B_{q/2+1}-B_{q/2}=-2B_{q/2}`$. So $`B_{q/2}=\kappa`$, and this is the coefficient of $`t^{q/2}`$ in $`Y(u)`$.

*Second fact.* $`A(u)\cdot c=[(1-t)[K]_{q+1}]_{q+2}`$. For odd $`q`$ the inner truncation does not matter. For even $`q`$ it removes exactly the term $`E`$ in the degrees up to $`q/2+1`$, and $`[(1-t)E]_{q+2}=E`$.

*(2.1) for $`uc`$.* From $`\Delta(uc)=2u\otimes1+\sum u_{(1)}\otimes u_{(2)}c`$ we get $`Y(uc)=Y(u)\cdot c+2A(u)`$. Here $`Y(u)\cdot c=[(1-t)B]_{q+1}=[fa-K-\hat fa]_{q+1}`$, since $`\widehat{Y(u)}`$ and $`\hat f\hat a`$ have only terms of higher degree. So $`Y(uc)=[fa+K-\hat fa]_{q+1}`$. By (1.2) and (1.3), $`\gamma(uc)-\hat\gamma(uc)=(1-t)(a+\hat a)`$. So the right side of (2.1) is $`[(f-\hat f)(a+\hat a)]_{q+1}=[fa+K-\hat fa]_{q+1}`$ as well.

*(2.1) for $`ud`$.* From $`\Delta(ud)=uc\otimes1+u\otimes c+\sum u_{(1)}\otimes u_{(2)}d`$ we get $`Y(ud)=Y(u)\cdot d+A(uc)+A(u)\cdot c`$. By (1.3), $`A(uc)=[fb-(1-t)K]_{q+2}=fb-[(1-t)K]_{q+2}`$. With (2.3) the sum is $`fb`$. The right side of (2.1) is $`[\ell_f(1-t)b]_{q+2}=[(f-\hat f)b]_{q+2}=fb`$, since $`\hat fb`$ has no terms below degree $`q/2+2`$.

*(2.2) for $`uc`$.* We have $`\mathrm{Pyr}(uc)=\mathrm{Pyr}(u)c+ud`$ and $`\mathrm{Pyr}(1)=c`$. So

```math
X(uc)=X(u)\cdot c+Y(u)\cdot d+2A(u)\cdot c=(fa)\cdot c+A(u)\cdot c+E=(1-t)fa+[(1-t)K]_{q+2}.
```

Here $`fa`$ is taken in $`M_{q+1}`$. By (1.3), $`f\gamma(uc)-A(uc)=(1-t)fa+fb-fb+[(1-t)K]_{q+2}`$, the same.

*(2.2) for $`ud`$.* We have $`\mathrm{Pyr}(ud)=\mathrm{Pyr}(u)d+udc`$ and $`\mathrm{Pyr}(c)=cc+d`$. So

```math
X(ud)=(X(u)+A(u))\cdot d+(Y(u)\cdot d+A(uc)+A(u)\cdot c)\cdot c=(fa)\cdot d+Y(ud)\cdot c=(fb)\cdot c .
```

Here $`(fa)\cdot d=0`$, because $`fa\in M_{q+1}`$ has degree at most $`q/2<(q+1)/2`$. And $`(fb)\cdot c=fb-[tfb]_{q+3}=f\gamma(ud)-A(ud)`$ by (1.3). ∎

**Corollary 2.** (i) $`\gamma(\mathrm{Pyr}(y))=\gamma(y)`$ for every $`\mathbf{cd}`$-polynomial $`y`$. (ii) Let $`f\ge0`$ and let $`y`$ be a homogeneous $`\mathbf{cd}`$-polynomial with $`\gamma(y)\ge0`$. Then $`Y_f(y)\ge0`$.

*Proof.* (i) This is (2.2) for $`p=0`$ and $`f=1`$: then $`A(w)=[\hat\gamma(w)]_{|w|+1}=0`$. (ii) Let $`r=|y|`$ and $`\gamma(y)=\sum_ia_it^i`$. By (2.1) the coefficient of $`t^j`$ in $`Y_f(y)`$, for $`j\le(p+r)/2`$, is $`\sum_ia_i(\ell_{j-i}-\ell_{j-r-1+i})`$ with $`\ell=\ell_f`$. Let $`x=j-i`$ and $`x'=j-r-1+i`$. Then $`x>x'`$ because $`i\le r/2`$, and $`x+x'=2j-r-1\lt p`$. So $`x`$ is at least as close to $`p/2`$ as $`x'`$. The coefficients of $`\ell_f`$ are symmetric about $`p/2`$ and unimodal, so $`\ell_x\ge\ell_{x'}`$. ∎

## 3. Local h-polynomials at a vertex

Let $`V`$ be a vertex of $`P`$. From now on $`x,y,z`$ denote faces that contain $`V`$, and $`\hat g(y/x)=t^{\dim y-\dim x}g(y/x)(1/t)`$ with $`\hat g(y/y)=1`$. Define polynomials $`\ell_x`$ recursively by

```math
\sum_{F\le y,\ V\notin F}g(F)\,(t-1)^{\dim y-1-\dim F}=\sum_{V\le x\le y}\ell_x\,\hat g(y/x). \tag{3.1}
```

For $`y=V`$ this gives $`\ell_V=1`$.

**Lemma 3.** The coefficients of $`\ell_x`$ are nonnegative, symmetric, $`t^{\dim x}\ell_x(1/t)=\ell_x`$, and unimodal.

*Proof.* Put $`V`$ at the origin. Let $`C`$ be the cone spanned by $`P`$ and $`C_x`$ its face spanned by $`x`$, so $`\dim C_x=\dim x`$. The cones over the faces $`F`$ of $`P`$ with $`V\notin F`$ form a fan $`\hat\Sigma`$ that subdivides $`C`$. Write $`P`$ as the set of points of $`C`$ with $`a_F\le1`$ for all facets $`F`$ not containing $`V`$, where $`a_F=1`$ on $`F`$. The function $`\max_Fa_F`$ is convex and piecewise linear on $`C`$, and it is positive away from the origin because $`P`$ is bounded. Its maximal domains of linearity are the cones over the facets $`F`$: if $`a_F(z)`$ is the maximum, then $`z/a_F(z)`$ lies in $`P`$ and on $`F`$. So it is strictly convex on $`\hat\Sigma`$.

Let $`\Sigma`$ be the fan of all faces of $`C`$ and $`\pi:\hat\Sigma\to\Sigma`$ the subdivision. By Karu's Theorem 1.1, $`\pi_*\mathcal L_{\hat\Sigma}=\bigoplus_xW_x\otimes\mathcal L_{C_x}`$, and multiplication by the convex function makes $`W_x`$ satisfy hard Lefschetz with centre $`\dim x`$, where linear functions have degree 2. So $`\lambda_x(t)=\sum_i\dim W_x^{2i}\,t^i`$ is nonnegative, symmetric about $`\dim x/2`$ and unimodal.

It remains to see $`\lambda_x=\ell_x`$. These are Stanley's local $`h`$-polynomials, as Karu notes. In detail, the stalk of $`\mathcal L_{C_x}`$ at $`C_y`$ has Poincaré polynomial $`g(y/x)`$. So the sections of $`\mathcal L_{\hat\Sigma}`$ over the part of $`\hat\Sigma`$ in $`C_y`$ have Poincaré polynomial $`H_y=\sum_x\lambda_xg(y/x)`$. By duality the sections vanishing on the boundary of $`C_y`$ have Poincaré polynomial $`t^{\dim y}H_y(1/t)=\sum_x\lambda_x\hat g(y/x)`$. The cellular complex computes the same polynomial as the left side of (3.1). ∎

For $`p=\dim x`$ put $`\nabla\ell_x=[(1-t)\ell_x]_p`$. By Lemma 3, $`\nabla\ell_x\ge0`$, $`(1-t)\ell_x=\nabla\ell_x-\widehat{\nabla\ell_x}`$, and $`\ell_x=\ell_f`$ for $`f=\nabla\ell_x`$ in the notation of Section 2. Also $`\nabla\ell_V=1`$.

**Lemma 4.** For every face $`y`$ containing $`V`$

```math
g(y)=\sum_{V\le x\le y}\nabla\ell_x\;g(y/x). \tag{3.2}
```

*Proof.* This holds for $`y=V`$. Let $`n=\dim y\ge1`$ and assume it for smaller faces. Split $`h(\partial y)`$ into the faces without $`V`$ and the faces with $`V`$. The first part is (3.1). In the second part insert the induction hypothesis:

```math
\sum_{V\le z\lt y}g(z)(t-1)^{n-1-\dim z}=\sum_{V\le x\lt y}\nabla\ell_x\sum_{x\le z\lt y}g(z/x)(t-1)^{n-1-\dim z}=\sum_{V\le x\lt y}\nabla\ell_x\,h(\partial(y/x)).
```

Multiply by $`1-t`$ and use (1.1). For $`x=y`$ the extra term $`\nabla\ell_y(g(y/y)-\hat g(y/y))`$ is zero. So

```math
(1-t)h(\partial y)=\sum_x\bigl(\nabla\ell_x-\widehat{\nabla\ell_x}\bigr)\hat g(y/x)+\nabla\ell_x\bigl(g(y/x)-\hat g(y/x)\bigr)
=\sum_x\nabla\ell_x\,g(y/x)-\widehat{\nabla\ell_x}\,\hat g(y/x).
```

The products $`\nabla\ell_xg(y/x)`$ have degree at most $`n/2`$. The products $`\widehat{\nabla\ell_x}\,\hat g(y/x)`$ are their images under $`F\mapsto t^{n+1}F(1/t)`$, with all terms of degree above $`n/2`$. Truncation gives (3.2). ∎

## 4. The classes D

For a face $`x>V`$ let $`\mathrm{st}(x)`$ be the union of the facets of $`x`$ that contain $`V`$, and let $`\mathrm{st}(x)'`$ be the sphere obtained by closing it with one new cell along its boundary. Put $`D_V=1`$ and $`D_x=\Phi(x)-\Phi(\mathrm{st}(x)')`$, a $`\mathbf{cd}`$-polynomial of degree $`\dim x`$. For an edge $`x`$ it is zero. Put $`\mathrm{Pyr}(\Phi(y/y))=1`$.

**Lemma 5.** For every face $`y`$ containing $`V`$

```math
\Phi(y)=\sum_{V\le x\le y}D_x\,\mathrm{Pyr}(\Phi(y/x)), \tag{4.1}
```

```math
\gamma(D_y)=\sum_{V\le z\le y}\bigl[\nabla\ell_z\,\hat g(y/z)\bigr]_{\dim y}. \tag{4.2}
```

*Proof.* Let $`\alpha_j`$ be the $`\mathbf{cd}`$-polynomials of [BE](https://www.ms.uky.edu/~jrge/Papers/Monotone.pdf), and write $`\alpha(z,x)=\alpha_{\dim x-\dim z}`$. Corollary 4.4 there says $`D_x=\Phi(x)-\sum_{V\le z\lt x}\Phi(z)\alpha(z,x)`$, and Proposition 4.6 says $`\mathrm{Pyr}(\Phi(y/z))-\alpha(z,y)=\sum_{z\lt x\lt y}\alpha(z,x)\mathrm{Pyr}(\Phi(y/x))`$. Therefore

```math
\sum_{V\lt x\lt y}D_x\mathrm{Pyr}(\Phi(y/x))=\sum_{V\lt x\lt y}\Phi(x)\mathrm{Pyr}(\Phi(y/x))-\sum_{V\le z\lt y}\Phi(z)\bigl(\mathrm{Pyr}(\Phi(y/z))-\alpha(z,y)\bigr)=\Phi(\mathrm{st}(y)')-\mathrm{Pyr}(\Phi(y/V)).
```

This is (4.1).

Let $`R_y`$ be the right side of (4.2). For a face $`z\lt y`$ take $`f=\nabla\ell_z`$, $`p=\dim z`$ and $`Z=y/z`$. By Lemma 1 and the coproduct formula, (2.2) for $`\Phi(Z)`$ reads

```math
\sum_{z\le x\le y}\bigl[\nabla\ell_z\,\hat g(x/z)\bigr]_{\dim x}\cdot\mathrm{Pyr}(\Phi(y/x))=\nabla\ell_z\,g(y/z).
```

For $`z=y`$ it is trivially true. Sum over $`z`$ and use (3.2): $`\sum_xR_x\cdot\mathrm{Pyr}(\Phi(y/x))=g(y)`$. Letting (4.1) act on $`1\in M_0`$ gives $`\sum_x\gamma(D_x)\cdot\mathrm{Pyr}(\Phi(y/x))=g(y)`$. Both relations determine their last terms $`R_y`$ and $`\gamma(D_y)`$ from the earlier ones. So $`R_y=\gamma(D_y)`$ by induction. ∎

The term $`z=V`$ in (4.2) is $`[\hat g(y/V)]_{\dim y}=0`$ for $`y\ne V`$, since $`\hat g(y/V)`$ has no terms below degree $`(\dim y+1)/2`$.

**Lemma 6 (Billera–Ehrenborg, Ehrenborg).** For $`x>V`$ all coefficients of $`D_x`$ are nonnegative. If $`v`$ is a word that begins with $`d`$, $`k=\dim x-|v|\ge0`$ and $`0\le m\le k/2`$, then $`\langle g_m^kv,D_x\rangle\ge0`$.

*Proof.* The facets of $`x`$ through $`V`$ form an initial segment of a line shelling of $`x`$. The first statement is Stanley's inequality, Proposition 4.1 of [BE](https://www.ms.uky.edu/~jrge/Papers/Monotone.pdf). The second is statement (b) in the proof of Theorem 3.1 of [E](https://www.ms.uky.edu/~jrge/Papers/Lifting.pdf), for $`H=g_m^k`$, $`u=1`$ and $`v\ne1`$. Its hypothesis $`\langle H,\Phi_Q\rangle\ge0`$ for all polytopes is Karu's theorem. ∎

## 5. Removing a right factor

For a word $`v`$ let $`A_v(y)`$ be the $`\mathbf{cd}`$-polynomial with $`y=A_v(y)\,v+(\text{words not ending in }v)`$. For a word $`v`$ that begins with $`d`$ let $`\nu_\omega\ge0`$ be the coefficient of $`v`$ in $`G^*(\omega)`$, for words $`\omega`$ of degree $`|v|-1`$.

**Lemma 7.** Let $`v`$ begin with $`d`$.

(i) For every $`\mathbf{cd}`$-polynomial $`y`$

```math
A_v(\mathrm{Pyr}(y))=\mathrm{Pyr}(A_v(y))+\sum_\omega\nu_\omega A_\omega(y). \tag{5.1}
```

(ii) Let $`f\in M_p`$, let $`W`$ be homogeneous of degree $`z`$ and $`r=z+1-|v|\ge0`$. With $`A`$ and $`Y_f`$ from Section 2

```math
f\cdot A_v(\mathrm{Pyr}(W))+\sum_{|W_{(1)}|\lt r}A(W_{(1)})\cdot A_v(\mathrm{Pyr}(W_{(2)}))
=f\,\gamma(A_v(W))+\sum_\omega\nu_\omega Y_f(A_\omega(W)). \tag{5.2}
```

*Proof.* (i) Let $`y`$ be a word and $`q=|y|+1-|v|`$. For $`q<0`$ all terms vanish. Note $`\mathrm{Pyr}(xx')=\mathrm{Pyr}(x)x'+xG^*(x')`$.

*Case 1: $`y=x\omega`$ with $`|x|=q`$.* Then $`|\omega|=|v|-1`$. A word in $`\mathrm{Pyr}(x)\omega`$ that ends in $`v`$ would give $`v=c\omega`$, which is impossible. The words in $`xG^*(\omega)`$ give $`\nu_\omega x`$. And $`A_v(y)=0`$, again because $`v\ne c\omega`$.

*Case 2: no such factorisation.* Then $`y=xdx'`$ with $`|x|=q-1`$, and all $`A_\omega(y)`$ vanish. The words in $`\mathrm{Pyr}(x)dx'`$ give $`\mathrm{Pyr}(x)`$ if $`v=dx'`$, and nothing otherwise. All words of $`G^*(dx')=dcx'+dG^*(x')`$ begin with $`d`$, so in $`xG^*(dx')`$ a letter $`d`$ covers the place where $`v`$ would have to begin. They give nothing. And $`A_v(y)=x`$ if $`v=dx'`$, and $`0`$ otherwise.

(ii) Let $`W`$ be a word. By (i) the left side is $`S_1+S_2`$ with

```math
S_1=f\cdot\mathrm{Pyr}(A_v(W))+\sum A(W_{(1)})\cdot\mathrm{Pyr}(A_v(W_{(2)})),\qquad
S_2=\sum_\omega\nu_\omega\Bigl(f\cdot A_\omega(W)+\sum_{|W_{(1)}|\lt r}A(W_{(1)})\cdot A_\omega(W_{(2)})\Bigr).
```

A term of $`\Delta W`$ splits one letter of $`W`$. Its right part consists of the letters after the split letter, preceded by a new letter $`c`$ in the case $`d\mapsto1\otimes c`$.

In $`S_1`$ the word $`v`$ begins with $`d`$ and so cannot use the new letter. Hence $`W=w_1v`$ with $`w_1=A_v(W)`$, and the sum runs over $`\Delta w_1`$. The condition $`|W_{(1)}|\lt r`$ holds because $`|w_1|=r-1`$. So $`S_1=X(w_1)=f\gamma(w_1)-A(w_1)`$ by (2.2), and $`S_1=0`$ if $`W`$ does not end in $`v`$.

In $`S_2`$ let $`W_{(2)}`$ end in $`\omega`$. If $`\omega`$ does not use the new letter, then $`W`$ ends in $`\omega`$ and the terms sum to $`\nu_\omega Y_f(A_\omega(W))`$, again with $`|W_{(1)}|\lt r`$ automatic. Otherwise $`\omega=c\omega'`$, $`W=W_{(1)}d\omega'`$ and $`W_{(2)}=\omega`$. As $`G^*(c\omega')=d\omega'+cG^*(\omega')`$, the number $`\nu_{c\omega'}`$ is 1 for $`v=d\omega'`$ and 0 otherwise. So this case occurs exactly if $`W=w_1v`$, and it contributes $`A(w_1)`$. It cancels the term $`-A(w_1)`$ in $`S_1`$. ∎

## 6. Proof of Theorem A

For a word $`w`$ and a homogeneous $`y`$ put $`N_w(y)=\gamma(A_w(y))`$. Its coefficient of $`t^m`$ is $`\langle g_m^kw,y\rangle`$ with $`k=|y|-|w|`$. So the claim is

```math
N_w(\Phi_P)\ \ge\ N_w(\mathrm{Pyr}(\Phi(P/V)))\ \ge\ N_w(\Phi_{\Delta^n}).
```

**Reduction.** Let $`w=cw'`$ and $`k'=|y|-|w'|`$. Then $`A_{w'}(y)=A_w(y)c+y'd`$ for some $`y'`$. The word $`d`$ only produces the power $`t^{k'/2}`$. So for $`i\le(k'-1)/2`$ the coefficient of $`t^i`$ in $`N_{w'}(y)`$ is the difference of the coefficients of $`t^i`$ and $`t^{i-1}`$ in $`N_w(y)`$. Hence every coefficient of $`N_w(y)`$ is a sum of coefficients of $`N_{w'}(y)`$. Repeating this, we may assume that $`w=1`$ or that $`w=v`$ begins with $`d`$.

**Nonnegativity.** $`N_w(\Phi_P)\ge0`$ for all words $`w`$ and all polytopes $`P`$. By the reduction it is enough to know this for $`w=1`$, which is Karu's theorem, and for $`w=v`$ beginning with $`d`$, which is Ehrenborg's lifting theorem.

**The word $`w=1`$.** By (3.2), whose term $`x=V`$ is $`g(P/V)`$, and Corollary 2(i), $`g(P)\ge g(P/V)=g(\mathrm{Pyr}(P/V))\ge1=g(\Delta^n)`$.

**First inequality for $`v`$ beginning with $`d`$.** Let $`k=n-|v|`$ and $`E_x=\mathrm{Pyr}(\Phi(P/x))`$ for $`x\lt P`$, $`E_P=1`$. So $`|E_x|=n-\dim x`$. By (4.1)

```math
N_v(\Phi_P)-N_v(\mathrm{Pyr}(\Phi(P/V)))=\sum_{V\lt x\le P}\gamma\bigl(A_v(D_xE_x)\bigr).
```

*Faces with $`\dim x>k`$.* Here $`|E_x|<|v|`$. If $`v`$ has no factorisation $`v=v_1v_2`$ with $`|v_2|=|E_x|`$, the term is zero. Otherwise it is $`\langle v_2,E_x\rangle\,\gamma(A_{v_1}(D_x))`$. The number $`\langle v_2,E_x\rangle`$ is a coefficient of the $`\mathbf{cd}`$-index of a polytope, or 1 for $`x=P`$, so it is nonnegative. The word $`v_1\ne1`$ begins with $`d`$, so $`\gamma(A_{v_1}(D_x))\ge0`$ by Lemma 6.

*Faces with $`\dim x\le k`$.* Here $`|E_x|\ge|v|`$ and $`\gamma(A_v(D_xE_x))=\gamma(D_x)\cdot A_v(E_x)`$. Insert (4.2), where the term $`z=V`$ is zero, and collect the terms with the same $`z`$. For fixed $`z`$ with $`V\lt z`$ and $`p=\dim z\le k`$ let $`f=\nabla\ell_z`$ and $`Z=P/z`$, a polytope of dimension $`n-1-p`$. The faces $`x`$ with $`z\lt x`$ and $`\dim x\le k`$ correspond to the nonempty faces $`L=x/z`$ of $`Z`$ with $`\dim L\lt k-p`$. As $`k-p=\dim Z+1-|v|`$, this is the number $`r`$ in (5.2) for $`W=\Phi(Z)`$. So the terms with this $`z`$ add up to the left side of (5.2), which equals

```math
\nabla\ell_z\,N_v(\Phi(Z))+\sum_\omega\nu_\omega\,Y_f(A_\omega(\Phi(Z))).
```

We have $`f=\nabla\ell_z\ge0`$ by Lemma 3, and $`N_v(\Phi(Z))\ge0`$ and $`N_\omega(\Phi(Z))\ge0`$ by the nonnegativity above. By Corollary 2(ii) the whole expression is nonnegative. This proves the first inequality.

**Second inequality.** Induction on $`n`$. For $`n\le1`$ there is only one polytope. Let $`Q=P/V`$, of dimension $`n-1`$. By (5.1) and Corollary 2(i)

```math
N_v(\mathrm{Pyr}(\Phi_Q))=N_v(\Phi_Q)+\sum_\omega\nu_\omega\,N_\omega(\Phi_Q),
```

where the first term is absent if $`|v|=n`$. All $`\nu_\omega`$ are nonnegative. By Theorem A in dimension $`n-1`$ the right side does not increase when $`Q`$ is replaced by $`\Delta^{n-1}`$. The result is $`N_v(\mathrm{Pyr}(\Phi_{\Delta^{n-1}}))=N_v(\Phi_{\Delta^n})`$. ∎

## 7. Proof of Corollary B

The right augmented Chow polynomial of $`P`$ is symmetric of degree $`n+1`$. Its $`\gamma`$-coefficients are $`\langle L_{n,q},\Phi_P\rangle`$ for $`0\le q\le\lfloor(n+1)/2\rfloor`$. Here $`L_{n,0}=c^n`$, and by Proposition 6.8 of [FFP](https://arxiv.org/abs/2609.22078) every $`L_{n,q}`$ with $`q\ge1`$ is a combination with nonnegative coefficients of words and of products $`u\,g_i^{2i}`$, where $`u`$ is a word and $`i\ge0`$.

Let $`{}^*`$ reverse words. Then $`\Phi_{P^*}=(\Phi_P)^*`$ for the polar polytope $`P^*`$, and $`g_i^{2i}`$ is invariant under $`{}^*`$. This is equation (11) of [FFP](https://arxiv.org/abs/2609.22078). So $`\langle u\,g_i^{2i},\Phi_P\rangle=\langle g_i^{2i}u^*,\Phi_{P^*}\rangle`$. By Theorem A this is at least its value for $`\Delta^n`$, which is its own polar. For a word $`w`$ use $`m=0`$, $`k=0`$. So all $`\gamma`$-coefficients of the right augmented Chow polynomial are at least those of $`\Delta^n`$.

The left augmented Chow polynomial of $`P`$ is the right one of $`P^*`$, so the same holds for it. ∎

The first inequality of Theorem A gives more: the $`\gamma`$-coefficients of the left augmented Chow polynomial of $`P`$ are at least those of $`\mathrm{Pyr}(P/V)`$ for every vertex $`V`$, and those of the right one are at least those of $`\mathrm{Pyr}(F)`$ for every facet $`F`$.

## 8. Remarks

**Ehrenborg's conjecture.** Conjecture 6.1 of [E](https://www.ms.uky.edu/~jrge/Papers/Lifting.pdf) predicts $`\langle uHv,\Phi_L-\Phi_{\Delta^n}\rangle\ge0`$ for Gorenstein\* lattices $`L`$, whenever $`H`$ is nonnegative on all such lattices, $`u`$ does not end in $`c`$, $`v`$ does not begin with $`c`$ and $`u,v`$ are not both 1. Theorem A proves this inequality for polytopes when $`H=g_m^k`$ and $`u=1`$, and by polarity when $`H=(g_m^k)^*`$ and $`v=1`$. The case with $`u`$ and $`v`$ both different from 1, general $`H`$, and general Gorenstein\* lattices are not treated here.

**Why polytopes.** Convexity enters through Karu's two theorems and through line shellings. The butterfly poset in Example 6.6 of [FFP](https://arxiv.org/abs/2609.22078) shows that the statement fails for Gorenstein\* posets.
