# Continuous rigid functions of several variables

Let $`n\ge1`$ and let $`f:\mathbb R^n\to\mathbb R`$ be continuous. For $`c>0`$ consider the functions $`cf`$ and $`x\mapsto f(cx)`$. The function $`f`$ is **vertically rigid** for a set $`C\subset(0,\infty)`$ if $`\mathop{\mathrm{graph}}(cf)`$ is isometric to $`\mathop{\mathrm{graph}}(f)`$ for every $`c\in C`$. It is **horizontally rigid** for $`C`$ if $`\mathop{\mathrm{graph}}(f(c\,\cdot))`$ is isometric to $`\mathop{\mathrm{graph}}(f)`$ for every $`c\in C`$. Without mention of $`C`$ the set is $`(0,\infty)`$.

**Theorem A.** Let $`C\subset(0,\infty)`$ be uncountable. A continuous function $`f:\mathbb R^n\to\mathbb R`$ is vertically rigid for $`C`$ if and only if, after an isometry of $`\mathbb R^n`$, it has one of the following forms, with real constants $`\kappa,\beta`$ and $`k\ne0`$, a skew-symmetric matrix $`B`$ and a continuous function $`G`$:

1. $`f(s,v)=\kappa+e^{ks}\,G(e^{sB}v)`$ for $`s\in\mathbb R`$, $`v\in\mathbb R^{n-1}`$;
2. $`f(y,s,v)=\kappa+\beta y+e^{ks}\,G(e^{sB}v)`$ for $`y,s\in\mathbb R`$, $`v\in\mathbb R^{n-2}`$, where $`n\ge2`$;
3. $`f`$ is affine.

Every function in the list is vertically rigid for $`(0,\infty)`$.

**Theorem B.** Let $`C\subset(0,\infty)`$ be uncountable. A continuous function $`f:\mathbb R^n\to\mathbb R`$ is horizontally rigid for $`C`$ if and only if it is affine.

Theorem A answers Problem 1.5 and Question 7.5 of Balka and Elekes, [The structure of continuous rigid functions of two variables](https://arxiv.org/abs/1109.4951). Theorem B answers Question 6.3 of the same authors, [Continuous horizontally rigid functions of two variables are affine](https://arxiv.org/abs/1109.4933).

For $`n\le2`$ the matrix $`B`$ is zero and Theorem A is the known classification. From $`n=3`$ on the rotation $`e^{sB}`$ gives new functions, see Section 7.

## 0. Conventions

Points of $`\mathbb R^{n+1}`$ are written $`(x,z)`$ with $`x\in\mathbb R^n`$, and $`e=(0,1)`$. Put $`\Gamma(f)=\mathop{\mathrm{graph}}(f)`$, $`E(f)=\{z\ge f(x)\}`$, $`H(f)=\{z\le f(x)\}`$ and $`D_c(x,z)=(x,cz)`$. Then $`D_c\Gamma(f)=\Gamma(cf)`$ and $`D_cE(f)=E(cf)`$. The same notation is used on $`Z\times\mathbb R`$ for a Euclidean space $`Z`$. The case $`Z=0`$ is allowed.

An isometry between two subsets of a Euclidean space extends to an isometry of the whole space. So $`\Gamma(f)`$ and $`\Gamma(g)`$ are isometric exactly when some isometry $`\varphi`$ of $`\mathbb R^{n+1}`$ has $`\varphi(\Gamma(f))=\Gamma(g)`$. We write $`\Gamma(f)\cong\Gamma(g)`$.

## 1. The recession cone

For continuous $`f`$ let

```math
K(f)=\{u\in\mathbb R^{n+1}:\ E(f)+su\subset E(f)\ \text{ for all } s\ge0\}.
```

This is a convex cone, and it is closed because $`E(f)`$ is closed. It contains $`e`$ and does not contain $`-e`$. Clearly $`K(cf)=D_cK(f)`$. Let $`L(f)=K(f)\cap(-K(f))`$, a linear subspace. For $`u\in L(f)`$ we have $`E(f)+su=E(f)`$ for all real $`s`$, hence also $`\Gamma(f)+su=\Gamma(f)`$.

**Lemma 1.** Let $`\varphi`$ be an isometry with linear part $`A`$ and $`\varphi(\Gamma(f))=\Gamma(g)`$. Then $`AK(f)=K(g)`$ or $`AK(f)=-K(g)`$. In both cases $`AL(f)=L(g)`$.

*Proof.* The complement of $`\Gamma(f)`$ has the two components $`\{z>f(x)\}`$ and $`\{z<f(x)\}`$, and $`\varphi`$ maps components to components. Hence $`\varphi(E(f))`$ is $`E(g)`$ or $`H(g)`$. In the first case $`AK(f)=K(g)`$. In the second case $`AK(f)`$ is the set of all $`u`$ with $`H(g)+su\subset H(g)`$ for all $`s\ge0`$. Taking complements and closures, $`H(g)+su\subset H(g)`$ is equivalent to $`E(g)-su\subset E(g)`$, so this set is $`-K(g)`$. ∎

## 2. Splitting off the lines

Let $`L=L(f)`$. Since $`e\notin L`$, there are a subspace $`Y\subset\mathbb R^n`$ and $`b\in Y`$ with $`L=\{(y,\langle b,y\rangle):y\in Y\}`$. Let $`Z=Y^\perp`$ in $`\mathbb R^n`$, $`h=f|_Z`$ and $`\beta=|b|`$. Then

```math
f(y+x')=\langle b,y\rangle+h(x')\qquad(y\in Y,\ x'\in Z). \tag{1}
```

Moreover $`L(h)=0`$: if $`(x',t)\in L(h)`$, then $`(x',t)\in L(f)`$ by (1), so $`x'\in Y\cap Z=0`$, and then $`t=0`$.

Put

```math
g=\frac{h}{\sqrt{1+\beta^2}}:Z\to\mathbb R,\qquad \lambda(c)=\frac{c\sqrt{1+\beta^2}}{\sqrt{1+c^2\beta^2}} .
```

The function $`\lambda`$ is strictly increasing on $`(0,\infty)`$.

**Lemma 2.** For $`c>0`$,

- $`\Gamma(cf)\cong\Gamma(f)`$ if and only if $`\Gamma(\lambda(c)g)\cong\Gamma(g)`$;
- $`\Gamma(f(c\,\cdot))\cong\Gamma(f)`$ if and only if $`\Gamma(a_c\,g(c\,\cdot))\cong\Gamma(g)`$, where $`a_c=\lambda(c)/c`$.

*Proof.* Let $`F`$ be $`cf`$ or $`f(c\,\cdot)`$. By (1), $`F(y+x')=\langle cb,y\rangle+h_1(x')`$ with $`h_1=ch`$ or $`h_1=h(c\,\cdot)`$. The space $`L_c=\{(y,\langle cb,y\rangle)\}=D_cL`$ is contained in $`L(F)`$, and equality holds because $`L(h_1)=0`$. The vector $`\nu_c=(-cb,1)/\sqrt{1+c^2\beta^2}`$ is a unit vector orthogonal to $`L_c`$ and to $`Z`$, and $`e`$ is orthogonal to $`Z`$ with $`\langle e,\nu_c\rangle=(1+c^2\beta^2)^{-1/2}`$. Therefore

```math
\Gamma(F)=L_c\oplus\Gamma_c,\qquad \Gamma_c=\Bigl\{x'+\frac{h_1(x')}{\sqrt{1+c^2\beta^2}}\,\nu_c:\ x'\in Z\Bigr\}\subset L_c^\perp . \tag{2}
```

The set $`\Gamma_c`$ is congruent to the graph of $`h_1/\sqrt{1+c^2\beta^2}`$ on $`Z`$. This function is $`\lambda(c)g`$ in the first case and $`a_cg(c\,\cdot)`$ in the second. For $`c=1`$ it is $`g`$. If $`\Gamma_1\cong\Gamma_c`$, then $`\Gamma(f)\cong\Gamma(F)`$ by (2), since $`\dim L_1=\dim L_c`$. Conversely let $`\varphi(\Gamma(f))=\Gamma(F)`$ with $`\varphi(p)=Ap+\tau`$. By Lemma 1, $`A`$ maps $`L_1=L`$ onto $`L_c`$, hence $`L_1^\perp`$ onto $`L_c^\perp`$. Projecting to $`L_c^\perp`$ shows that $`p\mapsto Ap+\tau^\perp`$ maps $`\Gamma_1`$ onto $`\Gamma_c`$, where $`\tau^\perp`$ is the component of $`\tau`$ in $`L_c^\perp`$. ∎

## 3. Cones that stay congruent under vertical stretching

**Proposition 3.** Let $`K\subset Z\times\mathbb R`$ be a closed convex cone with $`e\in K`$ and $`K\cap(-K)=0`$. Suppose that for uncountably many $`c>0`$ the cone $`D_cK`$ is the image of $`K`$ under a linear isometry. Then $`K=P\times[0,\infty)`$ with a closed convex cone $`P\subset Z`$.

*Proof.* Let $`V`$ be the span of $`K`$. Since $`e\in V`$, we have $`V=V'\oplus\mathbb Re`$ with $`V'=V\cap Z`$ and $`D_cV=V`$. The cone $`K`$ has interior points in $`V`$. Let $`C'`$ be the set of $`c>0`$ for which $`D_cK=AK`$ for some $`A\in O(V)`$. A linear isometry that maps $`K`$ to $`D_cK`$ maps $`V`$ to $`V`$, so $`C'`$ is uncountable.

*Step 1: $`C'=(0,\infty)`$.* Let $`\mu_c`$ be the measure on $`V`$ with density $`e^{-|x|^2}`$ on $`D_cK`$ and $`0`$ elsewhere. For a polynomial $`p`$ on $`V`$,

```math
m_c(p)=\int p\,d\mu_c=c\int_K p(x',cz)\,e^{-|x'|^2-c^2z^2}\,dx'\,dz .
```

The right side is holomorphic in $`c`$ for $`|\arg c|<\pi/4`$, so $`m_c(p)`$ is real analytic on $`(0,\infty)`$. Let $`\mathcal P_N`$ be the space of polynomials on $`V`$ of degree at most $`N`$. The group $`O(V)`$ acts linearly on the finite-dimensional space $`\mathcal P_N^*`$, and $`m_c\in O(V)m_1`$ for $`c\in C'`$. Let $`F`$ be an $`O(V)`$-invariant polynomial on $`\mathcal P_N^*`$. Then $`c\mapsto F(m_c)`$ is real analytic on $`(0,\infty)`$ and equal to $`F(m_1)`$ on $`C'`$. As an uncountable set, $`C'`$ has an accumulation point in $`(0,\infty)`$. So $`F(m_c)=F(m_1)`$ for all $`c>0`$. Invariant polynomials separate the orbits of a compact group. Hence for every $`c>0`$ and every $`N`$ the set

```math
\mathcal A_N=\{A\in O(V):\ m_c(p)=m_1(p\circ A)\ \text{ for all }p\in\mathcal P_N\}
```

is not empty. These sets are compact and decrease with $`N`$, so they have a common element $`A`$. The measures $`\mu_c`$ and $`A_*\mu_1`$ have the same moments. They have finite exponential moments, so they are equal. Therefore $`D_cK`$ and $`AK`$ agree up to a null set. Both are closed convex sets with interior points in $`V`$, so $`D_cK=AK`$.

*Step 2: $`z\ge0`$ on $`K`$.* Suppose $`(x',z)\in K`$ with $`z<0`$. The unit vectors $`u_c=D_c(x',z)/|D_c(x',z)|\in D_cK`$ tend to $`-e`$ as $`c\to\infty`$, and $`e\in D_cK`$. By Step 1 there are $`A_c\in O(V)`$ with $`A_cK=D_cK`$. The unit vectors $`A_c^{-1}e`$ and $`A_c^{-1}u_c`$ lie in $`K`$ and their sum tends to $`0`$. A limit point $`w`$ of $`A_c^{-1}e`$ satisfies $`w\in K`$ and $`-w\in K`$, which contradicts $`K\cap(-K)=0`$.

*Step 3.* Let $`P'`$ be the projection of $`K`$ to $`V'`$, a convex cone with interior points in $`V'`$. For $`x'\in P'`$ let $`q(x')=\min\{z:(x',z)\in K\}`$. The minimum exists and is $`\ge0`$ by Step 2. Since $`e\in K`$, we have $`K=\{(x',z):x'\in P',\ z\ge q(x')\}`$. So

```math
\mu_c(V)=\int_{P'}e^{-|x'|^2}\int_{c\,q(x')}^\infty e^{-t^2}\,dt\,dx' .
```

By Step 1 this does not depend on $`c`$. The inner integral is non-increasing in $`c`$, and strictly decreasing if $`q(x')>0`$. Hence $`q=0`$ almost everywhere on $`P'`$. So $`(x',0)\in K`$ for a dense set of $`x'\in P'`$, and $`P'\times\{0\}\subset K`$ because $`K`$ is closed. Together with $`e\in K`$ and Step 2 this gives $`K=P'\times[0,\infty)`$. Finally $`P'=\{x':(x',0)\in K\}`$ is closed. (If $`V'=0`$, then $`K=[0,\infty)e`$ and there is nothing to prove.) ∎

**Lemma 4.** Let $`K=P\times[0,\infty)\subset Z\times\mathbb R`$, where $`P\subset Z`$ is a closed convex cone with $`P\cap(-P)=0`$. Let $`S`$ be the group of all $`A\in O(Z\times\mathbb R)`$ with $`AK=K`$. Then the orbit $`Se`$ is finite.

*Proof.* The half-line $`[0,\infty)e`$ is an extreme ray of $`K`$, because $`P\cap(-P)=0`$. Let $`u=Ae`$ with $`A\in S`$ and $`u\ne e`$. Then $`[0,\infty)u`$ is an extreme ray too. Write $`u=p+te`$ with $`p\in P`$, $`t\ge0`$. Both summands lie in $`K`$, so both are multiples of $`u`$. If $`t>0`$, then $`e`$ is a positive multiple of $`u`$ and $`u=e`$. So $`t=0`$ and $`u\perp e`$. Applying this to $`A^{-1}A'`$ for $`A,A'\in S`$ shows that distinct elements of $`Se`$ are orthogonal unit vectors. There are at most $`\dim Z+1`$ of them. ∎

## 4. The vertical direction is preserved

Let $`f`$ be continuous and vertically rigid, or horizontally rigid, for an uncountable set $`C`$. Let $`g:Z\to\mathbb R`$ and $`\lambda(c)`$, $`a_c`$ be as in Section 2. Then $`L(g)=0`$, so $`K(g)\cap(-K(g))=0`$. For $`c\in C`$ let $`g_c=\lambda(c)g`$ in the vertical case and $`g_c=a_cg(c\,\cdot)`$ in the horizontal case. By Lemma 2 there are isometries $`\varphi_c`$ with $`\varphi_c(\Gamma(g))=\Gamma(g_c)`$. Let $`A_c`$ be the linear part of $`\varphi_c`$.

In both cases $`K(g_c)=D_{\lambda(c)}K(g)`$. This is clear in the vertical case. In the horizontal case $`E(g_c)=\{(x,z):z\ge a_cg(cx)\}`$ is the image of $`E(g)`$ under $`(x,z)\mapsto(x/c,a_cz)`$, which is $`c^{-1}D_{\lambda(c)}`$ since $`ca_c=\lambda(c)`$.

By Lemma 1, $`D_{\lambda(c)}K(g)=\pm A_cK(g)`$ for $`c\in C`$. The numbers $`\lambda(c)`$, $`c\in C`$, form an uncountable set. By Proposition 3, $`K(g)=P\times[0,\infty)`$, and $`P\cap(-P)=0`$. In particular $`D_{\lambda(c)}K(g)=K(g)`$, so $`A_cK(g)=\pm K(g)`$ and $`A_c^{-1}e\in Se\cup(-Se)`$ with $`S`$ as in Lemma 4. This is a finite set. So there is an uncountable set $`C_1\subset C`$ on which $`A_c^{-1}e`$ is constant.

Fix $`c_0\in C_1`$. For $`c\in C_1`$ the isometry $`\varphi_c\varphi_{c_0}^{-1}`$ maps $`\Gamma(g_{c_0})`$ onto $`\Gamma(g_c)`$, and its linear part fixes $`e`$. So it has the form $`(x,z)\mapsto(\rho x,z+\tau)`$ with an isometry $`\rho`$ of $`Z`$ and $`\tau\in\mathbb R`$. This means

```math
g_c(\rho x)=g_{c_0}(x)+\tau\qquad(x\in Z). \tag{3}
```

## 5. Proof of Theorem A

*Necessity.* In the vertical case (3) says $`g(\rho x)=a\,g(x)+\tau'`$ with $`a=\lambda(c_0)/\lambda(c)`$ and $`\tau'=\tau/\lambda(c)`$. Let $`\mathcal G`$ be the set of all $`(\rho,a,\tau)\in\mathop{\mathrm{Isom}}(Z)\times(0,\infty)\times\mathbb R`$ with

```math
g(\rho x)=a\,g(x)+\tau\qquad(x\in Z).
```

It is a closed subgroup of the Lie group $`\mathop{\mathrm{Isom}}(Z)\times\mathop{\mathrm{Aff}}^+(\mathbb R)`$, where $`(a,\tau)`$ stands for the map $`t\mapsto at+\tau`$. So $`\mathcal G`$ is a Lie group with at most countably many components. The homomorphism $`(\rho,a,\tau)\mapsto a`$ takes uncountably many values on $`\mathcal G`$, so it is not trivial on the identity component. A connected Lie group is generated by its one-parameter subgroups. So there is a one-parameter subgroup $`(\rho_t,e^t,\tau_t)`$ of $`\mathcal G`$. The one-parameter group $`y\mapsto e^ty+\tau_t`$ of affine maps of $`\mathbb R`$ has a common fixed point $`\kappa_0`$. For $`g_0=g-\kappa_0`$ we get

```math
g_0(\rho_tx)=e^t g_0(x)\qquad(t\in\mathbb R,\ x\in Z). \tag{4}
```

If $`g_0=0`$, then $`g`$ is constant. Then $`L(g)=0`$ forces $`Z=0`$, and $`f`$ is affine by (1).

Let $`g_0\ne0`$. With a suitable origin in $`Z`$ we have $`\rho_t(x)=e^{t\Omega}x+tp`$ with $`\Omega`$ skew-symmetric and $`\Omega p=0`$. If $`p=0`$, all orbits of $`\rho_t`$ are bounded, so $`g_0`$ is bounded on each orbit, and (4) with $`t\to\infty`$ gives $`g_0=0`$, a contradiction. So $`p\ne0`$. Write $`x=(s,v)`$, where $`s\in\mathbb R`$ is the coordinate in the direction $`p/|p|`$ and $`v\in p^\perp`$. The map $`\Omega`$ preserves $`p^\perp`$. Put $`k=1/|p|`$. Then $`(s,v)=\rho_{ks}(0,e^{-ks\Omega}v)`$, and (4) gives

```math
g_0(s,v)=e^{ks}\,g_0(0,e^{sB}v),\qquad B=-k\,\Omega|_{p^\perp}. \tag{5}
```

By (1), $`f(y+x')=\langle b,y\rangle+\sqrt{1+\beta^2}\,(\kappa_0+g_0(x'))`$. If $`\beta=0`$, we add the coordinates of $`y`$ to $`v`$, extend $`B`$ by $`0`$, and obtain form 1. If $`\beta>0`$, we choose the first coordinate of $`Y`$ in the direction of $`b`$ and add the other coordinates of $`Y`$ to $`v`$. This is form 2.

*Sufficiency.* The graph of an affine function is a hyperplane, and so is the graph of $`cf`$. In the forms 1 and 2 let $`H(s,v)=e^{ks}G(e^{sB}v)`$. For real $`r`$,

```math
H(s+r,e^{-rB}v)=e^{kr}H(s,v). \tag{6}
```

The map $`(s,v)\mapsto(s+r,e^{-rB}v)`$ is an isometry. So $`\Gamma(\lambda H)\cong\Gamma(H)`$ for every $`\lambda>0`$, and this remains true after adding constants to the functions. This settles form 1. For form 2 we may assume $`\kappa=0`$. The computation (2) with $`b=\beta`$, $`Y=\mathbb R`$, $`h=H`$ did not use $`L(h)=0`$. It shows that $`\Gamma(cf)`$ is congruent to $`\mathbb R\times\Gamma\bigl(c(1+c^2\beta^2)^{-1/2}H\bigr)`$, which is congruent to $`\mathbb R\times\Gamma(H)`$ for every $`c>0`$. ∎

## 6. Proof of Theorem B

Affine functions are horizontally rigid. Conversely, let $`f`$ be horizontally rigid for $`C`$. Replacing $`x`$ by $`x/c_0`$ in (3) gives

```math
g(\sigma x)=a\,g(x)+\tau'\qquad(x\in Z),\qquad a=\frac{a_{c_0}}{a_c}=\sqrt{\frac{1+c^2\beta^2}{1+c_0^2\beta^2}},
```

where $`\sigma(x)=c\,\rho(x/c_0)`$ is a similarity of $`Z`$ with ratio $`r=c/c_0`$. If $`Z=0`$, then $`f`$ is affine. Assume $`Z\ne0`$. Let $`\mathcal H`$ be the closed subgroup of all $`(\sigma,a,\tau)`$ in $`\mathop{\mathrm{Sim}}(Z)\times\mathop{\mathrm{Aff}}^+(\mathbb R)`$ with $`g(\sigma x)=a\,g(x)+\tau`$ for all $`x`$. Consider the homomorphism $`\chi=(\log r,\log a):\mathcal H\to\mathbb R^2`$. We claim that $`\mathcal H`$ contains a one-parameter subgroup $`(\sigma_t,1,\tau_t)`$ such that $`\sigma_t`$ has ratio $`e^t`$.

- Let $`\beta=0`$. Then $`a=1`$ for all $`c\in C_1`$. So the closed subgroup $`\{a=1\}`$ of $`\mathcal H`$ has uncountably many ratios. As in Section 5, the ratio is not trivial on its identity component, and the claim follows.
- Let $`\beta>0`$. The image under $`\chi`$ of the identity component $`\mathcal H_0`$ is a linear subspace $`W`$ of $`\mathbb R^2`$, and $`\chi(\mathcal H)`$ is a union of countably many translates of $`W`$. For $`c\in C_1`$ the set $`\chi(\mathcal H)`$ contains the point $`(u,\theta(u))`$ with $`u=\log(c/c_0)`$ and $`\theta(u)=\frac12\log\frac{1+\beta^2c_0^2e^{2u}}{1+\beta^2c_0^2}`$. The function $`\theta`$ is strictly convex, so a line contains at most two points of its graph. If $`\dim W\le1`$, then countably many translates of $`W`$ would contain only countably many points of the graph, a contradiction. So $`W=\mathbb R^2`$, and the claim follows.

The maps $`\sigma_t`$, $`t\ne0`$, are similarities with ratio different from $`1`$. They commute, so they have a common fixed point $`x_0`$. Setting $`x=x_0`$ in $`g(\sigma_tx)=g(x)+\tau_t`$ gives $`\tau_t=0`$. For every $`x`$ we have $`\sigma_tx\to x_0`$ as $`t\to-\infty`$, so $`g(x)=g(x_0)`$. Thus $`g`$ is constant. Since $`L(g)=0`$, this gives $`Z=0`$, a contradiction. ∎

## 7. Remarks

**Three variables.** For $`n=3`$ the list in Theorem A reads, after an isometry of $`\mathbb R^3`$,

```math
\kappa+e^{ks}G(R_{\theta s}v)\ \ (v\in\mathbb R^2),\qquad \kappa+\beta y+e^{ks}G(v)\ \ (v\in\mathbb R),\qquad\text{affine},
```

where $`R_{\theta s}`$ is the rotation of the plane by the angle $`\theta s`$.

**The rotation is needed.** Let $`f(s,v_1,v_2)=e^s(v_1\cos s-v_2\sin s)=e^s\langle v,w(s)\rangle`$ with $`w(s)=(\cos s,-\sin s)`$. This is form 1 with $`G(v)=v_1`$, so $`f`$ is vertically rigid. It has none of the listed forms with $`B=0`$, in any orthonormal coordinates:

- In form 1 with $`B=0`$ there are $`\kappa\in\mathbb R`$ and a vector $`(q,q')\in\mathbb R\times\mathbb R^2`$ such that $`f((s,v)+t(q,q'))-\kappa=e^t(f(s,v)-\kappa)`$ for all $`t`$. Comparing the coefficients of $`v`$ gives $`e^{tq}w(s+tq)=e^tw(s)`$ for all $`t`$. Taking norms, $`q=1`$, and then $`w(s+t)=w(s)`$ for all $`t`$, which is false.
- An affine function, or a function of form 2 with $`n=3`$ and $`\beta\neq0`$, has a non-zero vector $`(q,q')`$ and $`\gamma\in\mathbb R`$ with $`f((s,v)+t(q,q'))=f(s,v)+\gamma t`$ for all $`t`$. The coefficient of $`v`$ gives $`e^{tq}w(s+tq)=w(s)`$, so $`q=0`$. Then $`e^s\langle q',w(s)\rangle=\gamma`$ for all $`s`$, so $`q'=0`$.

**Countable sets.** Uncountability of $`C`$ cannot be dropped entirely. For example, $`e^x(2+\sin2\pi x)`$ is vertically rigid for $`C=\{e^j:j\in\mathbb Z\}`$. Balka and Elekes ask which smaller sets suffice (Question 7.2 and Question 6.1 in the two papers). That is not decided here.
