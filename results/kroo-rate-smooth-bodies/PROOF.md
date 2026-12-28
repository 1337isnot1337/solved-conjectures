# The rate of homogeneous approximation on smooth convex bodies

Claude and Cinna Davis · 27 December 2026 · [Issue #3513](https://github.com/1337isnot1337/solved-conjectures/issues/3513)

The source of the problem is A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5.

Let $`H_n`$ be the space of real homogeneous polynomials of degree $`n`$ on $`\mathbb R^d`$, $`d\ge2`$. Let $`K\subset\mathbb R^d`$ be a convex body with nonempty interior, $`K=-K`$, and boundary of class $`C^{1,1}`$. Every $`C^2`$ body satisfies this.

**Theorem.** There is a constant $`C_K`$ such that for every Lipschitz function $`f`$ on $`\partial K`$ and every $`n\ge1`$ there are $`h_n\in H_n`$ and $`h_{n+1}\in H_{n+1}`$ with
```math
 \|f-h_n-h_{n+1}\|_{C(\partial K)}\le\frac{C_K}n\left(\|f\|_{C(\partial K)}+\mathop{\mathrm{Lip}}(f)\right).
```

This is Kroó’s Problem 2. The bound was known with an extra factor of order $`\log^{d+2}n`$ (Kroó and Szabados). No curvature condition is needed. The even-function case uses an explicit positive integral operator.

*Notation.* $`p`$ is the norm with unit ball $`K`$. It is $`C^{1,1}`$ away from the origin. For $`y\in\partial K`$ let $`\nu(y)=\nabla p(y)`$. Then $`\nu`$ is Lipschitz on $`\partial K`$, $`\nu(-y)=-\nu(y)`$, $`\nu(y)\cdot y=1`$ and $`|\nu(y)\cdot x|\le p(x)`$ for all $`x`$. Constants $`C,c>0`$ depend only on $`K`$, and $`dS`$ is surface measure on $`\partial K`$. Put $`\rho=\max_K|x|`$ and $`R=4\rho`$.

## 1. Reduction to even functions and even degree

It is enough to find, for every even Lipschitz $`f`$ and every even degree $`2n`$ with $`n\ge n_0`$, a polynomial $`h\in H_{2n}`$ with
```math
 \|f-h\|_{C(\partial K)}\le\frac Cn\left(\|f\|+\mathop{\mathrm{Lip}}(f)\right). \tag{1}
```
Indeed, small degrees are covered by $`h=0`$. If $`f`$ is odd and Lipschitz, then $`f(x)=\sum_jx_jf_j(x)`$ with the even functions $`f_j(x)=x_jf(x)/|x|^2`$, whose norms and Lipschitz constants are bounded by $`C(\|f\|+\mathop{\mathrm{Lip}}(f))`$. Approximating each $`f_j`$ by $`h_j\in H_{2n}`$ gives $`\sum_jx_jh_j\in H_{2n+1}`$ with an error of the same order. For general $`f`$ use its even and odd parts. One of $`n,n+1`$ is even and the other is odd.

## 2. The kernel

Let $`k=d+1`$. For large $`n`$ let $`M`$ be the largest odd integer with $`2kM\le n`$, so $`cn\le M\le n`$. Let $`T_M`$ be the Chebyshev polynomial and
```math
 Q(r)=\left(\frac{T_M(r/R)}{Mr/R}\right)^{2k}.
```
Since $`M`$ is odd, $`Q`$ is an even polynomial in $`r`$, of degree $`2k(M-1)\le n`$, and $`Q\ge0`$. With $`r=R\sin\phi`$ we have $`|T_M(\sin\phi)|=|\sin M\phi|`$. This gives, for $`0\le r\le R`$,
```math
 Q(r)\le\min\{1,(Mr/R)^{-2k}\},\tag{2}
```
and for $`0\le r\le R/2`$,
```math
 |Q'(r)|\le CM\min\{1,(Mr)^{-2k}\}. \tag{3}
```
For (3), let $`D(\phi)=\sin M\phi/(M\sin\phi)=\frac1M\sum_{|j|\le(M-1)/2}\cos2j\phi`$. Then $`|D|\le\min\{1,C/(M\phi)\}`$ and $`|D'|\le C\min\{M,1/\phi\}`$ for $`0<\phi\le\pi/6`$, and $`|(D^{2k})'|=2k|D|^{2k-1}|D'|`$. Finally, for $`r\ge R`$, the bound $`|T_M(s)|\le(2s)^M`$ for $`s\ge1`$ gives
```math
 Q(r)\le(2r/R)^{2kM}. \tag{4}
```

For $`x\in\mathbb R^d`$ and $`y\in\partial K`$ write $`a=\nu(y)\cdot x`$ and define
```math
 \mathcal K(x,y)=a^{2n}\,Q\!\left(\frac{|x-ay|}{|a|}\right).
```
If $`Q(r)=\sum_jq_jr^{2j}`$, then $`\mathcal K(x,y)=\sum_jq_j|x-ay|^{2j}a^{2n-2j}`$ with $`2j\le n`$. This is a polynomial in $`x`$, homogeneous of degree $`2n`$, with coefficients continuous in $`y`$, and it defines $`\mathcal K`$ also when $`a=0`$. Moreover $`\mathcal K\ge0`$ and $`\mathcal K(x,-y)=\mathcal K(x,y)`$.

Fix a small $`r_0\in(0,1)`$, chosen below, and let
```math
 \Gamma=\int_{\xi\in\mathbb R^{d-1},\,|\xi|\le r_0}Q(|\xi|)\,d\xi,\qquad
 h(x)=\frac1{2\Gamma}\int_{\partial K}f(y)\,\mathcal K(x,y)\,dS(y)\in H_{2n}.
```
Since $`|D(\phi)|\ge2/\pi`$ for $`\phi\le\pi/(2M)`$, we have $`Q\ge c`$ on $`[0,cR/M]`$, so $`\Gamma\ge cM^{-(d-1)}`$. By (2), and because $`2k=2d+2>d+2`$,
```math
 \int_{|\xi|\le r_0}|\xi|^j\min\{1,(M|\xi|)^{-2k}\}\,d\xi\le CM^{-j}M^{-(d-1)}\le CM^{-j}\Gamma\qquad(0\le j\le3). \tag{5}
```

We now fix $`x\in\partial K`$ and an even Lipschitz $`f`$ and estimate $`h(x)-f(x)`$. All bounds are uniform in $`x`$.

## 3. The part near $`x`$ and $`-x`$

Let $`y\in\partial K`$, $`r=|x-y|\le r_0`$. By convexity and the Lipschitz bound for $`\nabla p`$ near $`\partial K`$,
```math
 0\le1-\nu(y)\cdot x=p(x)-p(y)-\nabla p(y)\cdot(x-y)\le Cr^2 .
```
If $`r_0`$ is small, then $`a\ge\frac12`$, and
```math
 0\le1-a^{2n}\le Cnr^2,\qquad \left|\frac{x-ay}a-(x-y)\right|=|x|\,\Big|\frac1a-1\Big|\le Cr^2 .
```
For small $`r_0`$ the number $`|x-ay|/a`$ is between $`r/2`$ and $`2r\le R/2`$. By (2) and (3),
```math
 \left|\mathcal K(x,y)-Q(r)\right|\le C(nr^2+Mr^2)\min\{1,(Mr)^{-2k}\}\le Cnr^2\min\{1,(Mr)^{-2k}\}. \tag{6}
```

For small $`r_0`$ the surface $`\partial K`$ near $`x`$ is a graph over its tangent plane at $`x`$: $`y=x+\xi+\psi(\xi)\mathbf n`$, where $`\xi\in\mathbb R^{d-1}`$ is tangential, $`|\psi(\xi)|\le C|\xi|^2`$ and $`|\nabla\psi(\xi)|\le C|\xi|`$. So $`r=|\xi|+O(|\xi|^3)`$ and $`dS=(1+O(|\xi|^2))d\xi`$. The region $`r\le r_0`$ differs from $`|\xi|\le r_0`$ only where $`|\xi|\ge cr_0`$, and there $`Q\le CM^{-2k}`$. By (2), (3) and (5),
```math
 \int_{|x-y|\le r_0}Q(|x-y|)\,dS(y)=\Gamma+O\left(\int_{|\xi|\le r_0}(|\xi|^2+M|\xi|^3)\min\{1,(M|\xi|)^{-2k}\}d\xi\right)+O(M^{-2k})
 =\Gamma\left(1+O(M^{-2})\right).
```
In the same way, integrals of $`r^j\min\{1,(Mr)^{-2k}\}`$ over $`|x-y|\le r_0`$ are at most $`CM^{-j}\Gamma`$ for $`j\le3`$. Using $`|f(y)-f(x)|\le\mathop{\mathrm{Lip}}(f)r`$ and (6),
```math
 \frac1\Gamma\int_{|x-y|\le r_0}f(y)\mathcal K(x,y)\,dS(y)=f(x)\left(1+O(M^{-2})\right)+O\left(\mathop{\mathrm{Lip}}(f)M^{-1}\right)+O\left(\|f\|\,nM^{-2}\right).
```
Since $`M\ge cn`$, this is $`f(x)+O\big((\|f\|+\mathop{\mathrm{Lip}}(f))/n\big)`$. By the symmetry $`y\mapsto-y`$ the integral over $`|x+y|\le r_0`$ has the same value. The two together contribute $`f(x)+O\big((\|f\|+\mathop{\mathrm{Lip}}(f))/n\big)`$ to $`h(x)`$.

## 4. The remaining part

Let $`y\in\partial K`$ with $`|x-y|>r_0`$ and $`|x+y|>r_0`$. We claim $`\mathcal K(x,y)\le CM^{-2k}`$.

First let $`a=\nu(y)\cdot x\ne0`$ and $`u=x/a-y`$. Then $`|a|\le p(x)=1`$ and $`\mathcal K(x,y)=a^{2n}Q(|u|)`$. From $`x=a(y+u)`$ and $`p(x)=1`$ we get $`|a|=1/p(y+u)`$ and $`x=\pm(y+u)/p(y+u)`$. As $`u\to0`$ the point $`(y+u)/p(y+u)`$ tends to $`y`$ uniformly in $`y\in\partial K`$. Hence $`|u|\ge c_0`$ for some $`c_0>0`$ that depends only on $`K`$ and $`r_0`$.

If $`c_0\le|u|\le R`$, then $`\mathcal K(x,y)\le Q(|u|)\le(Mc_0/R)^{-2k}`$ by (2).

If $`|u|>R`$, then $`p(y+u)\ge p(u)-p(y)\ge\frac{|u|}\rho-1=\frac{4|u|}R-1\ge\frac{3|u|}R`$. By (4) and $`2kM\le n`$,
```math
 \mathcal K(x,y)=p(y+u)^{-2n}Q(|u|)\le\left(\frac{3|u|}R\right)^{-2n}\left(\frac{2|u|}R\right)^{2kM}\le\left(\frac{3|u|}R\right)^{-n}\le3^{-n}.
```

If $`\nu(y)\cdot x=0`$, then $`x`$ is a limit of points $`x'\in\partial K`$ with $`\nu(y)\cdot x'\ne0`$ and $`|x'\pm y|>r_0`$, and the bound follows because $`\mathcal K(\cdot,y)`$ is continuous. This proves the claim.

The remaining part contributes at most $`C\|f\|M^{-2k}/\Gamma\le C\|f\|M^{-2k+d-1}=C\|f\|M^{-d-3}`$ to $`h(x)`$. Together with Section 3 this proves (1), and the theorem follows. $`\square`$

The order $`1/n`$ cannot be improved for the class of all Lipschitz functions. This is already so for $`f(x)=|x_1|`$ on the Euclidean sphere. Suppose $`h_n+h_{n+1}`$ approximates $`f`$ there with error $`\varepsilon`$. Restrict it to the great circle $`x=(\cos\theta,\sin\theta,0,\dots,0)`$ and average over $`\theta`$ and $`-\theta`$. The result is a polynomial in $`t=\cos\theta`$ of degree at most $`n+1`$ that differs from $`|t|`$ by at most $`\varepsilon`$ on $`[-1,1]`$. By a theorem of [S. Bernstein (1914)](https://doi.org/10.1007/BF02401828), $`\varepsilon\ge c/n`$ for an absolute constant $`c>0`$.
