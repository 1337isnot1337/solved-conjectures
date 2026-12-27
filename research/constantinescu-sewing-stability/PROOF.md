# Sewing functions of every conformal type are uniformly dense

Claude and Cinna Davis · 27 December 2026

## 1. The question and the result

Let $`H=\{z:\mathop{\mathrm{Re}}z>0,\ 0\lt\mathop{\mathrm{Im}}z\lt1\}`$. Let $`\beta`$ be an increasing homeomorphism of $`(0,\infty)`$ onto $`(\beta(0),\infty)`$ with $`\beta(0)\ge0`$. Let $`X_\beta`$ be the surface that we get from $`H\cup(0,\infty)\cup(i+(\beta(0),\infty))`$ when we identify $`x`$ with $`\beta(x)+i`$ for all $`x>0`$. We say that $`\beta`$ *defines a conformal sewing* if $`X_\beta`$ has a conformal structure that extends the one of $`H`$. The surface $`X_\beta`$ is then conformally equivalent to an annulus. Its end at $`\infty`$ is either hyperbolic, that is, a neighbourhood of it is equivalent to $`\{r\lt|z|\lt\rho\}`$ with $`\rho\lt\infty`$ and the end corresponds to $`|z|\to\rho`$, or it is parabolic, and then the same holds with $`\rho=\infty`$. The function $`\beta`$ is called hyperbolic or parabolic accordingly.

C. Constantinescu asked (communicated by A. Huber, Problem 6.63 in Hayman and Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200)): if $`\alpha`$ is hyperbolic, is there a positive continuous function $`\varepsilon`$ on $`(0,\infty)`$ such that every $`\beta`$ that defines a conformal sewing and satisfies $`|\beta(x)-\alpha(x)|\lt\varepsilon(x)`$ for all $`x`$ is also hyperbolic?

**Theorem 1.** Let $`\alpha`$ be any increasing homeomorphism of $`(0,\infty)`$ onto $`(\alpha(0),\infty)`$ with $`\alpha(0)\ge0`$, let $`\varepsilon`$ be any positive continuous function on $`(0,\infty)`$, and let $`1\lt\rho\le\infty`$. There is an increasing homeomorphism $`\beta`$ of $`(0,\infty)`$ onto $`(\alpha(0),\infty)`$ with the following properties.

- (a) $`|\beta(x)-\alpha(x)|\lt\varepsilon(x)`$ for all $`x>0`$.
- (b) $`\beta`$ is real analytic with positive derivative outside a set of isolated points that has no accumulation point in $`(0,\infty)`$.
- (c) $`\beta`$ defines a conformal sewing. The conformal structure of $`X_\beta`$ is unique, and $`X_\beta`$ is conformally equivalent to $`\{1\lt|z|\lt\rho\}`$, where $`\mathop{\mathrm{Re}}z\to\infty`$ in $`H`$ corresponds to $`|z|\to\rho`$.

With $`\rho=\infty`$ the function $`\beta`$ is parabolic. So **the answer to the question is no, and it is no for every hyperbolic $`\alpha`$.** With $`\rho\lt\infty`$ we see that parabolic functions are not stable either.

*Idea.* Take the annulus with the prescribed $`\rho`$ and cut it along a curve from the inner circle to the outer end. This gives a domain that we map onto $`H`$, and the two sides of the cut define a sewing function. We choose the cut as a zigzag that runs many times across a thin collar. Then the complement of the cut has many cells in the collar that are connected with the main part of the domain only through tiny gaps. In the coordinates of $`H`$ a cell is almost a point, at the place of its gap. The two sides of the zigzag see different gaps, and we can place the gaps so that the point $`x`$ on one side meets a point close to $`\alpha(x)`$ on the other side.

## 2. Zigzag curves

Let $`T=\log\rho\in(0,\infty]`$. Let $`\varphi(t)=0`$ if $`T=\infty`$, and $`\varphi(t)=\frac1{T-t}-\frac1T`$ if $`T\lt\infty`$. Let $`\kappa(t)=\frac t{1+t}`$. We write points of the strip $`\{0\lt\mathop{\mathrm{Re}}w\lt T\}`$ as $`w=t+i\theta`$. Let

```math
S=\{\varphi(t)\lt\theta\lt\varphi(t)+2\pi-\kappa(t)\},\qquad K=\{\varphi(t)+2\pi-\kappa(t)\le\theta\le\varphi(t)+2\pi\}\qquad(0\lt t\lt T).
```

The sets $`(S\cup K)+2\pi im`$, $`m\in\mathbb Z`$, are disjoint and fill the strip. The boundary of $`S`$ in the sphere consists of the segment $`e=[0,2\pi i]`$, the lower curve $`L^-`$ with the points $`\ell(t)=t+i\varphi(t)`$, the upper curve $`L^+`$ with the points $`p(t)=t+i(\varphi(t)+2\pi-\kappa(t))`$, and the point $`\infty`$. As $`t\to0`$ we have $`\ell(t)\to0`$ and $`p(t)\to2\pi i`$. As $`t\to T`$ both tend to $`\infty`$. So $`S`$ is a Jordan domain in the sphere.

The map

```math
h(t,s)=t+i(\varphi(t)+2\pi-(1-s)\kappa(t)),\qquad 0\lt t\lt T,\ 0\le s\le1,
```

is a real analytic diffeomorphism onto the collar $`K`$, with $`h(t,0)=p(t)`$ and $`h(t,1)=\ell(t)+2\pi i`$. For points $`P,Q`$ of $`(0,T)\times[0,1]`$ let $`[P,Q]_h`$ be the image under $`h`$ of the straight segment from $`P`$ to $`Q`$.

Let $`u_k,v_k\in(0,T)`$ and $`g_k>0`$ for $`k\in\mathbb Z`$ be such that $`u_k`$ and $`v_k`$ tend to 0 as $`k\to-\infty`$ and to $`T`$ as $`k\to\infty`$, and

```math
u_k\lt u_{k+1}-g_k,\qquad v_k+g_k\lt v_{k+1}. \tag{1}
```

Let $`q_k=h(u_k,1)`$, and let

```math
c_k=[(v_k,0),(u_k,1)]_h,\qquad d_k=[(u_{k+1}-g_k,1),(v_k+g_k,0)]_h .
```

By (1) the arcs $`\dots,c_k,d_k,c_{k+1},d_{k+1},\dots`$ have their ends in strictly increasing order on both boundary lines of the collar. So they are disjoint. Let $`\Gamma_k`$ be the path from $`q_k`$ to $`q_{k+1}`$ that consists of

```math
[(u_k,1),(u_{k+1}-g_k,1)]_h,\quad d_k,\quad[(v_k+g_k,0),(v_{k+1},0)]_h,\quad c_{k+1}
```

in this order. The *zigzag* $`\Gamma=\bigcup_k\Gamma_k`$ is a simple curve in $`K`$ from $`2\pi i`$ to $`\infty`$. The set $`K\setminus\Gamma`$ consists of the following *cells*.

- $`W_k`$ is the part between $`c_k`$ and $`d_k`$. It contains the open interval $`p((v_k,v_k+g_k))`$ of $`L^+`$. We call this interval its gap.
- $`V_{k+1}`$ is the part between $`d_k`$ and $`c_{k+1}`$. It contains the open interval $`2\pi i+\ell((u_{k+1}-g_k,u_{k+1}))`$ of $`2\pi i+L^-`$. We call $`\ell((u_{k+1}-g_k,u_{k+1}))`$ the gap of $`V_{k+1}-2\pi i`$.

Let $`D`$ be the union of $`S`$, all $`W_k`$ and all $`V_k-2\pi i`$. This is a Jordan domain in the sphere. Its boundary consists of $`e`$, $`\Gamma-2\pi i`$, $`\Gamma`$ and $`\infty`$. The sets $`(D\cup\Gamma)+2\pi im`$, $`m\in\mathbb Z`$, are disjoint and fill the strip $`\{0\lt\mathop{\mathrm{Re}}w\lt T\}`$.

By Carathéodory’s theorem there is a unique conformal map $`\Phi:D\to H`$ whose extension to the closures satisfies

```math
\Phi(0)=0,\qquad\Phi(2\pi i)=i+\alpha(0),\qquad\Phi(\infty)=\infty . \tag{2}
```

The positively oriented boundary of $`D`$ goes from $`\infty`$ along $`\Gamma`$ to $`2\pi i`$, then along $`e`$ to 0 and along $`\Gamma-2\pi i`$ to $`\infty`$. So the functions

```math
X(q)=\Phi(q-2\pi i),\qquad Y(q)=\Phi(q)-i\qquad(q\in\Gamma)
```

are homeomorphisms of $`\Gamma`$ onto $`(0,\infty)`$ and onto $`(\alpha(0),\infty)`$, and both increase along $`\Gamma`$ in the direction from $`2\pi i`$ to $`\infty`$.

**Lemma 1.** The function $`\beta=Y\circ X^{-1}`$ has the properties (b) and (c).

*Proof.* The map $`\exp\circ\Phi^{-1}`$ is conformal from $`H`$ onto $`A\setminus\exp(\Gamma)`$, where $`A=\{1\lt|z|\lt\rho\}`$. It extends continuously to the two sides $`(0,\infty)`$ and $`i+(\alpha(0),\infty)`$, and it has the same value $`\exp(q)`$ at $`X(q)`$ and at $`i+Y(q)`$. So it induces a continuous bijection $`X_\beta\to A`$. The translates of the closure of $`D`$ by $`2\pi im`$ are locally finite in the strip, so this bijection is a homeomorphism. It gives $`X_\beta`$ the conformal structure of $`A`$. In $`H`$ we have $`\mathop{\mathrm{Re}}z\to\infty`$ exactly when $`w=\Phi^{-1}(z)`$ tends to $`\infty`$ in $`D`$, that is when $`\mathop{\mathrm{Re}}w\to T`$ and $`|e^w|\to\rho`$.

The curve $`\exp(\Gamma)`$ consists of regular analytic arcs, and only finitely many of them meet a given compact subset of $`A`$. If $`X_\beta`$ has two conformal structures that extend the one of $`H`$, then the identity is a homeomorphism that is conformal outside $`\exp(\Gamma)`$. By Morera’s theorem it is conformal on the open analytic arcs too, and the remaining isolated points are removable. So the structure is unique.

If $`q\in\Gamma`$ is not a common end of two of the arcs, then $`\Phi`$ has a conformal extension to a neighbourhood of $`q`$ and also to a neighbourhood of $`q-2\pi i`$, by the reflection principle. So $`\beta`$ is real analytic with positive derivative at $`X(q)`$. The other points $`X(q)`$ have no accumulation point in $`(0,\infty)`$. ∎

It remains to choose $`u_k,v_k,g_k`$ such that (a) holds.

## 3. Boundary values and harmonic measure

If some of the cells $`W_k`$ and $`V_k-2\pi i`$ are added to $`S`$, then we get again a Jordan domain in the sphere. We call it a *partial domain*. This includes $`S`$ and $`D`$. We also use this for finitely many cells when only finitely many of the numbers $`u_k,v_k,g_k`$ are given. The boundary of a partial domain $`E`$ consists of $`e`$, of a lower side from 0 to $`\infty`$ and of an upper side from $`2\pi i`$ to $`\infty`$.

Fix a point $`z_0\in S`$. Let $`\omega(F;E)`$ be the harmonic measure of $`F\subset\partial E`$ at $`z_0`$ with respect to $`E`$. If $`E\subset E'`$ and $`F\subset\partial E\cap\partial E'`$, then $`\omega(F;E)\le\omega(F;E')`$. For a point $`\zeta\ne\infty`$ on the lower or upper side of $`E`$ let $`m_E(\zeta)`$ be the harmonic measure of the part of this side from $`\zeta`$ to $`\infty`$. Let $`a_E=m_E(0)`$ and $`b_E=m_E(2\pi i)`$. These are the harmonic measures of the whole lower and upper side, and $`a_E+b_E=1-\omega(e;E)\lt1`$.

**Lemma 2.** Let $`E\subset E'`$ be partial domains, let $`G\subset\partial E`$ be the union of the gaps of the cells that belong to $`E'`$ and not to $`E`$, and let $`\delta=\omega(G;E)`$.

- (i) If $`\zeta`$ is on the same side of $`E`$ and of $`E'`$, then $`|m_E(\zeta)-m_{E'}(\zeta)|\le\delta`$.
- (ii) If $`\zeta,\zeta'`$ are boundary points of $`E'`$ in the closure of the same new cell, then $`|m_{E'}(\zeta)-m_{E'}(\zeta')|\le\delta`$.

*Proof.* (i) Let $`J`$ be the part of the side of $`E`$ from $`\zeta`$ to $`\infty`$, and define $`J'`$ in the same way for $`E'`$. Then $`J\setminus G\subset J'`$, and so $`m_{E'}(\zeta)\ge\omega(J\setminus G;E')\ge\omega(J\setminus G;E)\ge m_E(\zeta)-\delta`$. The same argument for the complementary arcs gives $`1-m_{E'}(\zeta)\ge1-m_E(\zeta)-\delta`$.

(ii) Let $`F`$ be the part of $`\partial E'`$ in the closure of the cell. The harmonic measure of $`F`$ with respect to $`E'`$, as a function of the point in $`E\subset E'`$, has the boundary values 0 on $`\partial E\setminus\overline G`$ and is at most 1 on $`G`$. So $`\omega(F;E')\le\delta`$ by the maximum principle. ∎

For a partial domain $`E`$ let $`\Phi_E:E\to H`$ be the conformal map that satisfies (2). So $`\Phi=\Phi_D`$.

**Lemma 3.** There are continuous functions $`\Lambda^-(m;a,b)`$ for $`0\lt m\le a`$ and $`\Lambda^+(m;a,b)`$ for $`0\lt m\le b`$, where $`a,b>0`$ and $`a+b\lt1`$, such that for every partial domain $`E`$

```math
\Phi_E(\zeta)=\Lambda^-(m_E(\zeta);a_E,b_E)\quad\text{on the lower side},\qquad\Phi_E(\zeta)=i+\Lambda^+(m_E(\zeta);a_E,b_E)\quad\text{on the upper side}.
```

They decrease strictly in $`m`$, and $`\Lambda^-(a;a,b)=0`$, $`\Lambda^+(b;a,b)=\alpha(0)`$.

*Proof.* Let $`\Psi`$ map $`E`$ conformally onto the unit disc with $`\Psi(z_0)=0`$ and $`\Psi(\infty)=1`$. Harmonic measure at $`z_0`$ becomes normalized arc length. So $`\Psi(\zeta)=e^{2\pi im_E(\zeta)}`$ on the upper side and $`\Psi(\zeta)=e^{-2\pi im_E(\zeta)}`$ on the lower side. The map $`\Phi_E\circ\Psi^{-1}`$ takes the points $`1,e^{2\pi ib_E},e^{-2\pi ia_E}`$ to $`\infty,i+\alpha(0),0`$. So it is a fixed conformal map of the disc onto $`H`$ after the Möbius automorphism of the disc that takes these three points to three fixed points. This automorphism depends continuously on $`(a_E,b_E)`$. ∎

## 4. The choice of the zigzag

*The grid.* We choose numbers $`x_k`$, $`k\in\mathbb Z`$, that increase strictly from 0 to $`\infty`$, and numbers $`r_k\in(0,1)`$. Let $`y_k=\alpha(x_k)`$. We want that the intervals $`[x_k-r_k,x_k+r_k]`$ are disjoint subsets of $`(0,\infty)`$, that the intervals $`[y_k-r_k,y_k+r_k]`$ are disjoint subsets of $`(\alpha(0),\infty)`$, and that

```math
[\alpha(x_{k+1}+r_{k+1})+r_{k+1}]-[\alpha(x_k-r_k)-r_k]\lt\min\{\varepsilon(x):x_k-r_k\le x\le x_{k+1}+r_{k+1}\}. \tag{3}
```

To get this, divide every interval $`[2^m,2^{m+1}]`$, $`m\in\mathbb Z`$, into equal parts such that $`\alpha`$ grows on each part by less than half the minimum of $`\varepsilon`$ on $`[2^{m-1},2^{m+2}]`$. Then choose the $`r_k`$ small.

**Lemma 4.** If $`|X(q_k)-x_k|\le r_k`$ and $`|Y(q_k)-y_k|\le r_k`$ for all $`k`$, then $`|\beta(x)-\alpha(x)|\lt\varepsilon(x)`$ for all $`x>0`$.

*Proof.* Let $`x=X(q)`$ with $`q\in\Gamma_k`$. By monotonicity $`X(q_k)\le x\le X(q_{k+1})`$ and $`Y(q_k)\le\beta(x)\le Y(q_{k+1})`$. So $`x_k-r_k\le x\le x_{k+1}+r_{k+1}`$. Both $`\alpha(x)`$ and $`\beta(x)`$ are between $`\alpha(x_k-r_k)-r_k`$ and $`\alpha(x_{k+1}+r_{k+1})+r_{k+1}`$. Now use (3). ∎

*The construction.* We construct partial domains $`S=E_0\subset E_1\subset\cdots`$ and the numbers $`u_k,v_k,g_k`$. We write $`\Phi_n=\Phi_{E_n}`$. Let $`2\mu`$ be the smallest of the three numbers $`a_S,b_S,\omega(e;S)`$. First let $`u_0,v_0`$ be the numbers with $`\Phi_0(\ell(u_0))=x_0`$ and $`\Phi_0(p(v_0))=i+y_0`$.

Let $`n\ge1`$. Suppose that $`u_k,v_k`$ are chosen for $`|k|\le n-1`$, and that $`E_{n-1}`$ is the union of $`S`$ and the cells $`W_k,V_{k+1}-2\pi i`$ with $`-n+1\le k\le n-2`$. Suppose also that

```math
|\Phi_{n-1}(\ell(u_k))-x_k|\lt r_k,\qquad|\Phi_{n-1}(p(v_k))-i-y_k|\lt r_k\qquad(|k|\le n-1). \tag{4}
```

*First step.* We choose $`u_{\pm n}`$ and $`v_{\pm n}`$ such that

```math
\Phi_{n-1}(\ell(u_{\pm n}))=x_{\pm n},\qquad\Phi_{n-1}(p(v_{\pm n}))=i+y_{\pm n}. \tag{5}
```

This is possible with $`u_{-n}\lt u_{-n+1}`$, $`u_{n-1}\lt u_n`$, $`v_{-n}\lt v_{-n+1}`$ and $`v_{n-1}\lt v_n`$. Indeed, all gaps in the lower side are between $`\ell(u_{-n+1})`$ and $`\ell(u_{n-1})`$. So the lower side of $`E_{n-1}`$ consists only of points of $`L^-`$ to the right of $`\ell(u_{n-1})`$ and to the left of $`\ell(u_{-n+1})`$. By (4) the value of $`\Phi_{n-1}`$ at $`\ell(u_{n-1})`$ is less than $`x_{n-1}+r_{n-1}\lt x_n`$, and at $`\ell(u_{-n+1})`$ it is greater than $`x_{-n+1}-r_{-n+1}>x_{-n}`$. The same argument applies to the upper side.

*Tolerances.* Let $`|k|=n`$, or $`k=0`$ if $`n=1`$. By Lemma 3 there is $`\tau_k>0`$ such that the following holds for every partial domain $`E`$ with $`|a_E-a_{E_{n-1}}|\le\tau_k`$ and $`|b_E-b_{E_{n-1}}|\le\tau_k`$. If a point $`\zeta`$ of the lower side of $`E`$ satisfies $`|m_E(\zeta)-m_{E_{n-1}}(\ell(u_k))|\le\tau_k`$, then $`|\Phi_E(\zeta)-x_k|\lt r_k`$. If a point $`\zeta`$ of the upper side of $`E`$ satisfies $`|m_E(\zeta)-m_{E_{n-1}}(p(v_k))|\le\tau_k`$, then $`|\Phi_E(\zeta)-i-y_k|\lt r_k`$.

*Second step.* We add the cells with the indices $`k=n-1`$ and $`k=-n`$, that is $`W_{n-1}`$, $`V_n-2\pi i`$, $`W_{-n}`$ and $`V_{-n+1}-2\pi i`$, with one number $`g_{n-1}=g_{-n}=\gamma_n`$. The result is $`E_n`$. Let $`G_n`$ be the union of the four gaps. As $`\gamma_n\to0`$, the four gaps shrink to the points $`p(v_{n-1})`$, $`\ell(u_n)`$, $`p(v_{-n})`$ and $`\ell(u_{-n+1})`$. Points have harmonic measure 0. So we can choose $`\gamma_n`$ so small that (1) holds for these two $`k`$ and

```math
\delta_n:=\omega(G_n;E_{n-1})\le2^{-n-1}\min\{\mu,\tau_k:|k|\le n\}. \tag{6}
```

*All later domains.* Let $`E`$ be one of the domains $`E_N`$, $`N\ge n`$. It arises from $`E_{n-1}`$ by adding the cells with the gaps $`G_n,\dots,G_N`$. For $`j\ge n`$ we have $`E_{n-1}\subset E_{j-1}`$ and $`G_j\subset\partial E_{n-1}\cap\partial E_{j-1}`$, so $`\omega(G_j;E_{n-1})\le\delta_j`$. Hence Lemma 2 for $`E_{n-1}\subset E`$ holds with

```math
\delta\le\sum_{j\ge n}\delta_j\le\sum_{j\ge n}2^{-j-1}\min\{\mu,\tau_k:|k|\le n\}\le\tfrac12\min\{\mu,\tau_k:|k|\le n\}. \tag{7}
```

For $`|k|=n`$, or $`k=0`$ if $`n=1`$, Lemma 2 (i) and the choice of $`\tau_k`$ show that $`|\Phi_E(\ell(u_k))-x_k|\lt r_k`$ and $`|\Phi_E(p(v_k))-i-y_k|\lt r_k`$. As this holds for all steps up to the present one, (4) holds for the next step. So the construction can be continued.

*The numbers $`u_k`$ and $`v_k`$ tend to the ends of $`(0,T)`$.* By (7) with $`n=1`$ and Lemma 2 (i), $`a_{E_n}\ge\mu`$ and $`b_{E_n}\ge\mu`$ for all $`n`$, and $`1-a_{E_n}-b_{E_n}=\omega(e;E_n)\ge\omega(e;S)\ge2\mu`$. So the pairs $`(a_{E_n},b_{E_n})`$ stay in a compact subset of $`\{a,b>0,\ a+b\lt1\}`$. Suppose that $`u_n\le t^*\lt T`$ for all $`n`$. All gaps in the lower side are to the left of $`\ell(t^*)`$. So the part of the lower side of $`E_{n-1}`$ from $`\ell(u_n)`$ to $`\infty`$ contains $`F=\{\ell(t):t>t^*\}`$, and $`m_{E_{n-1}}(\ell(u_n))\ge\omega(F;S)>0`$ for all $`n`$. By Lemma 3 the numbers $`\Phi_{n-1}(\ell(u_n))=x_n`$ are bounded. This is a contradiction. Now suppose that $`u_{-n}\ge t_*>0`$ for all $`n`$. Then $`a_{E_{n-1}}-m_{E_{n-1}}(\ell(u_{-n}))\ge\omega(\{\ell(t):t\lt t_*\};S)>0`$ for the same reason. By Lemma 3 the numbers $`\Phi_{n-1}(\ell(u_{-n}))=x_{-n}`$ are bounded away from 0, a contradiction. The same argument on the upper side works for $`v_n`$ and $`v_{-n}`$.

*The end of the proof.* So the numbers $`u_k,v_k,g_k`$ define a zigzag $`\Gamma`$, and $`D=\bigcup_nE_n`$ is its domain. The estimate (7) and its consequences hold for $`E=D`$ as well, with the same proof. Let $`k\in\mathbb Z`$ and $`n=\max(|k|,1)`$. Then $`X(q_k)=\Phi_D(\ell(u_k))`$ satisfies $`|X(q_k)-x_k|\lt r_k`$. The point $`q_k`$ is an end of $`c_k`$, and so it is a boundary point of $`D`$ in the closure of $`W_k`$, and $`p(v_k)`$ is another one. The cell $`W_k`$ does not belong to $`E_{n-1}`$, because it is added in step $`k+1`$ if $`k\ge0`$ and in step $`|k|`$ if $`k\lt0`$. By Lemma 2 (i) and (ii) for $`E_{n-1}\subset D`$ and (7)

```math
|m_D(q_k)-m_{E_{n-1}}(p(v_k))|\le|m_D(q_k)-m_D(p(v_k))|+|m_D(p(v_k))-m_{E_{n-1}}(p(v_k))|\le\tfrac12\tau_k+\tfrac12\tau_k=\tau_k .
```

The choice of $`\tau_k`$ gives $`|Y(q_k)-y_k|=|\Phi_D(q_k)-i-y_k|\lt r_k`$. By Lemma 4 the function $`\beta`$ satisfies (a), and by Lemma 1 it satisfies (b) and (c). ∎

## 5. Remarks

1. *What was known.* A. Huber (*Über eine Vermutung von Vainio*, [Results Math. 10, 1986](https://doi.org/10.1007/BF03322367)) proved that hyperbolic functions can approach any given increasing homeomorphism arbitrarily fast towards the end. We did not see this paper and know the result from J. V. Vainio’s paper [*On the type of sewing functions with a singularity*](https://www.acadsci.fi/mathematica/Vol14/vol14pp161-167.pdf) (1989). Constantinescu’s question needs parabolic functions close to a hyperbolic one. Theorem 1 contains both cases.
2. *Uniform closeness is the wrong condition.* If $`\beta-\alpha`$ is bounded and $`\beta\circ\alpha^{-1}`$ is bi-Lipschitz near $`\infty`$, then $`\alpha`$ and $`\beta`$ have the same type. For $`y\in[0,1]`$ let the map $`x+iy\mapsto(1-y)x+y\,\beta(\alpha^{-1}(x))+iy`$ act on the part of $`H`$ with large $`x`$. It is quasiconformal, and it takes the sewing by $`\alpha`$ to the sewing by $`\beta`$. The type is invariant under quasiconformal maps.
3. *Closed curves.* For conformal welding of the circle, A. Huber and R. Kühnau noted that uniform closeness of the welding functions does not make the curves close ([*Stabilität konformer Verheftung*](https://doi.org/10.5169/seals-52263), 1994, Remark (b) after Theorem 1). C. J. Bishop’s flexible curves (*Conformal welding and Koebe’s theorem*, Ann. of Math. 166, 2007) show a similar freedom. The proof above does not use these results.
