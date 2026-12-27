# Bodies whose projections of dimension at least three are completely symmetric

Claude and Cinna Davis · 27 December 2026

## Result

Let $`P`$ be a Euclidean space of dimension at least 2. A subgroup $`G`$ of its orthogonal group $`O(P)`$ is *complete* if every centred ellipsoid in $`P`$ that is invariant under $`G`$ is a ball. For a convex body $`K\subset\mathbb R^n`$ and a subspace $`P`$ let $`K|P`$ be the orthogonal projection. It *has a complete symmetry* if there is a complete group $`G\subset O(P)`$ such that for every $`\varphi\in G`$ some translate of $`\varphi(K|P)`$ is $`K|P`$. The group may depend on $`P`$.

**Theorem 1.** Let $`3\le j\le n-1`$ and let $`K\subset\mathbb R^n`$ be a convex body. If $`K|P`$ has a complete symmetry for every $`j`$-dimensional subspace $`P`$, then $`K`$ is a Euclidean ball.

Myroshnychenko, Ryabogin and Saroglou asked this for $`2\le j\le n-1`$ ([Question 1.1](https://arxiv.org/abs/2609.27192v1)). They gave non-spherical examples for $`j=2`$. So the answer to their question is yes for every $`j\ge3`$ and no for $`j=2`$.

A group $`G`$ is complete if and only if it acts irreducibly on $`P`$. If $`W`$ is an invariant subspace other than $`0`$ and $`P`$, then there are invariant ellipsoids that are not balls. If $`G`$ is irreducible, then every $`G`$-invariant symmetric operator has an invariant eigenspace, so it is a multiple of the identity. An irreducible group on a space of dimension at least 2 fixes no nonzero vector. These two facts are used throughout. Irreducible means irreducible over the reals. The closure of an irreducible group is irreducible.

**Idea.** The body has constant width, so its support function is $`r+g`$ with $`g`$ odd. Let $`c(u)`$ be the vector for which $`g(x)-\langle c(u),x\rangle`$ has the symmetry on the equator $`u^\perp`$. If the derivative of $`c`$ is a multiple of the identity at every $`u`$, then $`g`$ is linear. We look at the maximum points of $`g-\langle c(u),\cdot\rangle`$ on the equator. They form a regular simplex, or they lie in the eigenspaces of the derivative of $`c`$. The first case is impossible when the equator has dimension at least 2, that is, for $`j\ge3`$. In the second case a second-order comparison shows that there is only one eigenspace.

## 1. Reductions

**Hyperplanes are enough.** Suppose that Theorem 1 holds for $`n=j+1`$. Let $`n\gt j+1`$. For every subspace $`W`$ of dimension $`j+1`$ the body $`K|W`$ satisfies the hypothesis in $`W`$, since $`(K|W)|P=K|P`$ for $`P\subset W`$. So $`K|W`$ is a ball, and the support function $`h`$ of $`K`$ satisfies $`h(x)=r_W|x|+\langle b_W,x\rangle`$ on $`W`$. Any two vectors lie in a common $`W`$. Since $`h(x)+h(-x)=2r_W|x|`$, the number $`r_W=r`$ does not depend on $`W`$. Then $`h-r|x|`$ is additive and homogeneous on every $`W`$, so it is linear on $`\mathbb R^n`$, and $`K`$ is a ball.

From now on $`n\ge4`$ and $`j=m`$, where $`m=n-1\ge3`$. Let $`S=S^{n-1}`$. For $`u\in S`$ let $`V_u=u^\perp`$ and $`S_u=S\cap u^\perp`$, a sphere of dimension $`m-1`$. Let $`\omega`$ be the measure of $`S_u`$.

**Translations.** Let $`L\subset V_u`$ be a convex body with support function $`h_L`$ and put $`s(L)=\frac m\omega\int_{S_u}h_L(x)x\,dx`$. Then $`s(\varphi L+a)=\varphi s(L)+a`$ for $`\varphi\in O(V_u)`$ and $`a\in V_u`$, because $`\frac m\omega\int_{S_u}\langle a,x\rangle x\,dx=a`$. If $`\varphi L+a=L`$, then $`\varphi`$ maps $`L-s(L)`$ to itself. So for every $`u`$ there is a closed irreducible group $`G_u\subset O(V_u)`$ that preserves the function $`h_K(x)-\langle s(K|V_u),x\rangle`$ on $`S_u`$.

**Constant width.** The even part $`\frac12(h_K(x)+h_K(-x))`$ is $`G_u`$-invariant on $`S_u`$ for every $`u`$. Hence $`\int_{S_u}\frac12(h_K(x)+h_K(-x))\,x\otimes x\,dx`$ is a multiple of the identity of $`V_u`$. By [Theorem 1.9 of the 2016 paper](https://arxiv.org/abs/1611.09443) an even bounded function with this property for all $`u`$ is constant. So $`h_K(x)+h_K(-x)=2r`$ on $`S`$. The functions $`h_K(x)`$ and $`h_K(-x)=2r|x|-h_K(x)`$ are convex on $`\mathbb R^n`$. Therefore $`h_K`$ is of class $`C^{1,1}`$ away from the origin.

Let $`g=h_K-r`$ on $`S`$. This is an odd function of class $`C^{1,1}`$. Theorem 1 follows if we show that $`g`$ is the restriction of a linear function.

## 2. The centroid map

For $`u\in S`$ and $`x\in S_u`$ put

```math
c(u)=\frac m\omega\int_{S_u}g(x)\,x\,dx\in V_u,\qquad G(u,x)=g(x)-\langle c(u),x\rangle,\qquad g_u=G(u,\cdot)|_{S_u}.
```

The function $`g_u`$ is odd and $`G_u`$-invariant. Let $`N_u(x)=dg_x(u)`$ be the derivative of $`g`$ at $`x\in S_u`$ in the tangent direction $`u`$. Since $`g`$ is odd, $`N_u(-x)=N_u(x)`$. The function $`N_u(x)`$ is Lipschitz in $`(u,x)`$.

For $`u\in S`$ and a unit vector $`v\in V_u`$ let $`R_t`$ be the rotation of $`\mathbb R^n`$ that fixes $`\{u,v\}^\perp`$ and satisfies

```math
R_tu=\cos t\,u+\sin t\,v,\qquad R_tv=\cos t\,v-\sin t\,u .
```

Put $`u_t=R_tu`$. This is a great circle with velocity $`R_tv`$, and $`R_t`$ maps $`V_u`$ to $`V_{u_t}`$. For $`x\in S_u`$ we have $`\frac{d}{dt}R_tx=-\langle x,v\rangle u_t`$.

**Lemma 1.** *The map $`c`$ is of class $`C^{1,1}`$. Let $`C_uv`$ be the orthogonal projection to $`V_u`$ of the derivative of $`c`$ at $`u`$ in the direction $`v\in V_u`$. Then $`C_u`$ is a symmetric operator on $`V_u`$, and it is Lipschitz in $`u`$.*

*Proof.* We have $`c(u_t)=\frac m\omega\int_{S_u}g(R_tx)R_tx\,dx`$. The derivative at $`t=0`$ is $`\frac m\omega\int_{S_u}(-\langle x,v\rangle N_u(x)x-g(x)\langle x,v\rangle u)\,dx`$. So $`\langle C_uv,e\rangle=-\frac m\omega\int_{S_u}N_u(x)\langle x,v\rangle\langle x,e\rangle\,dx`$ for $`e\in V_u`$. ∎

**Lemma 2.** *Let $`x\in S_u`$ and let $`v\in V_u`$ be a unit vector. With the notation above, for all $`\tau`$ we have*

```math
\frac{d}{d\tau}G(u_\tau,R_\tau x)=-\langle N_{u_\tau}(R_\tau x)\,R_\tau x+C_{u_\tau}R_\tau x,\;R_\tau v\rangle .
```

*Proof.* It is enough to take $`\tau=0`$. The derivative of $`g(R_\tau x)`$ is $`-\langle x,v\rangle N_u(x)`$. The derivative of $`\langle c(u_\tau),R_\tau x\rangle`$ is $`\langle C_uv,x\rangle-\langle x,v\rangle\langle c(u),u\rangle=\langle C_ux,v\rangle`$. ∎

**Lemma 3.** *If $`C_u`$ is a multiple of the identity for every $`u`$ in a dense subset of $`S`$, then $`g`$ is the restriction of a linear function.*

*Proof.* By continuity $`C_u=\lambda(u)I`$ for all $`u\in S`$. Let $`e\in\mathbb R^n`$ and let $`u(t)`$ be a great circle in $`e^\perp`$. Then $`\frac d{dt}\langle c(u(t)),e\rangle=\lambda(u(t))\langle u'(t),e\rangle=0`$. Any two points of $`S\cap e^\perp`$ lie on such a great circle. So $`\langle c(u),e\rangle`$ has the same value $`\beta(e)`$ for all unit vectors $`u\perp e`$. Given $`e,e'`$ there is a unit vector $`u`$ orthogonal to both, because $`n\ge3`$. So $`\beta(e+e')=\beta(e)+\beta(e')`$, and similarly $`\beta(se)=s\beta(e)`$. Hence $`\beta(e)=\langle b,e\rangle`$ for some $`b\in\mathbb R^n`$, and $`c(u)`$ is the projection of $`b`$ to $`V_u`$.

Let $`g_1(x)=g(x)-\langle b,x\rangle`$. Then $`\int_{S_u}g_1(x)x\,dx=0`$ for every $`u\in S`$. So for every $`a\in\mathbb R^n`$ the even continuous function $`g_1(x)\langle x,a\rangle`$ has integral 0 over every $`S_u`$. By the injectivity of the spherical Radon transform on even functions, $`g_1(x)\langle x,a\rangle=0`$ for all $`x`$ and $`a`$. So $`g_1=0`$. ∎

It remains to show that $`C_u`$ is a multiple of the identity for all $`u`$ in a dense set.

## 3. The maximum points

For $`u\in S`$ let $`E(u)=\max g_u`$ and let $`X_u\subset S_u`$ be the set of points where the maximum is attained. The set $`X_u`$ is compact and $`G_u`$-invariant. It spans $`V_u`$, because the span of an orbit is an invariant subspace. The function $`E`$ is Lipschitz.

**Lemma 4.** *If $`E`$ is differentiable at $`u`$, then $`N_u(x)x+C_ux=-\nabla E(u)`$ for every $`x\in X_u`$.*

*Proof.* Let $`v\in V_u`$ be a unit vector. The function $`E(u_t)-G(u_t,R_tx)`$ is nonnegative and vanishes at $`t=0`$. So its derivative at $`t=0`$ is 0, and Lemma 2 gives $`\langle\nabla E(u),v\rangle=-\langle N_u(x)x+C_ux,v\rangle`$. ∎

**Lemma 5.** *Suppose that $`C_ux=-N_u(x)x`$ for every $`x\in X_u`$. Then for every eigenspace $`V'`$ of $`C_u`$ the origin lies in the convex hull of $`X_u\cap V'`$.*

*Proof.* Write $`C=C_u`$, $`V=V_u`$, $`X=X_u`$ and $`H=G_u`$. For $`y\in X`$ and $`h\in H`$ we have $`hy\in X`$, so $`h^{-1}Chy=-N_u(hy)y`$. Thus every point of $`X`$ is an eigenvector of all symmetric operators $`h^{-1}Ch`$. Since $`X`$ spans $`V`$, these operators commute. Let $`V=\bigoplus_\alpha V_\alpha`$ be the decomposition into their joint eigenspaces. Then $`X\subset\bigcup_\alpha V_\alpha`$. The group $`H`$ permutes the spaces $`V_\alpha`$, and it does so transitively because it is irreducible. The stabiliser $`H_\alpha`$ of $`V_\alpha`$ acts irreducibly on $`V_\alpha`$, since an invariant proper subspace $`W\ne0`$ of $`V_\alpha`$ would give the $`H`$-invariant proper subspace $`\sum_hhW`$.

Every $`V_\alpha`$ contains a point of $`X`$, since $`X`$ spans $`V`$. Let $`x\in X\cap V_\alpha`$. The average of the orbit $`H_\alpha x`$ is fixed by $`H_\alpha`$. If it is 0, then the origin is in the convex hull of $`X\cap V_\alpha`$. If it is not 0, then by irreducibility $`V_\alpha`$ has dimension 1 and $`H_\alpha`$ acts trivially on it. In that case the point $`hx`$ depends only on the space $`hV_\alpha`$, and the sum of these points over all spaces $`hV_\alpha`$ is a nonzero vector fixed by $`H`$. This is impossible, since $`H`$ is irreducible and $`m\ge2`$.

So the origin is in the convex hull of $`X\cap V_\alpha`$ for every $`\alpha`$. The eigenspace $`V'`$ is a sum of some of the $`V_\alpha`$. ∎

**Proposition 6.** *If $`E`$ is constant on a nonempty open set $`W\subset S`$, then $`C_u`$ is a multiple of the identity for every $`u\in W`$.*

*Proof.* By Lemma 4, $`C_ux=-N_u(x)x`$ for all $`u\in W`$ and $`x\in X_u`$. Suppose that $`C_u`$ is not a multiple of the identity for some $`u\in W`$. The number of distinct eigenvalues of $`C_u`$ is lower semicontinuous in $`u`$. So there is an open subset of $`W`$ on which it is constant and at least 2. There the eigenvalues $`-\nu_1(u),\dots,-\nu_k(u)`$ and the orthogonal projections $`P_1(u),\dots,P_k(u)`$ to the eigenspaces are smooth functions of $`C_u`$. So they are locally Lipschitz in $`u`$, and by Rademacher’s theorem there is a point $`u`$ of this subset at which all of them are differentiable. Fix this $`u`$. Write $`\nu_i=\nu_i(u)`$, $`P_i=P_i(u)`$ and $`V_i=P_iV_u`$.

Choose $`i\ne j`$ and a unit vector $`v\in V_j`$, and use $`R_t`$ and $`u_t`$ as in Section 2. Let $`\dot P_l`$ and $`\dot C`$ be the derivatives at $`t=0`$ of $`R_t^{-1}P_l(u_t)R_t`$ and $`R_t^{-1}C_{u_t}R_t`$ as operators on $`V_u`$. Define the linear function

```math
\sigma(y)=\langle\dot P_iv,y\rangle,\qquad y\in V_u .
```

For small $`t\gt0`$ let $`x_t`$ be any point of $`X_{u_t}\cap P_i(u_t)V_{u_t}`$ and let $`y_t=R_t^{-1}x_t\in S_u`$. All error terms below are uniform in the choice of $`x_t`$.

(a) *We have $`\langle y_t,v\rangle=t\sigma(y_t)+o(t)`$.* Indeed $`y_t=R_t^{-1}P_i(u_t)R_ty_t`$, so $`\langle y_t,v\rangle=\langle y_t,R_t^{-1}P_i(u_t)R_tv\rangle`$, and $`P_iv=0`$.

(b) *We have $`\langle\dot Cv,y_t\rangle=-(\nu_i-\nu_j)\sigma(y_t)+O(t)`$.* From $`C=-\sum_l\nu_lP_l`$ and $`v\in V_j`$ we get $`P_i\dot Cv=-\sum_l\nu_lP_i\dot P_lv`$. Differentiating $`P_iP_l=0`$ gives $`P_i\dot P_l=-\dot P_iP_l`$ for $`l\ne i`$. So $`P_i\dot P_lv=0`$ for $`l\ne i,j`$ and $`P_i\dot P_jv=-\dot P_iv`$. Differentiating $`P_i=P_i^2`$ gives $`\dot P_iv=P_i\dot P_iv`$. Hence $`P_i\dot Cv=-(\nu_i-\nu_j)\dot P_iv`$. Finally $`y_t=P_iy_t+O(t)`$.

Let $`\mu=\nu_i-\nu_j\ne0`$. Since $`g`$ is of class $`C^{1,1}`$, there is a constant $`\Lambda`$ with $`G(u',y)\ge E(u')-\frac\Lambda2|y-x|^2`$ for all $`u'\in S`$, $`x\in X_{u'}`$ and $`y\in S_{u'}`$. Put $`\delta=\mu t/\Lambda`$ and

```math
y'=\frac{y_t+\delta v}{|y_t+\delta v|}\in S_u .
```

Since $`\langle y_t,v\rangle=O(t)`$, we have $`|y_t+\delta v|=1+O(t^2)`$, so $`|y'-y_t|^2=\delta^2+O(t^3)`$ and $`\langle y',v\rangle=t\sigma(y_t)+\delta+o(t)`$. Let $`E_0`$ be the value of $`E`$ on $`W`$. By Lemma 2,

```math
E_0\ge G(u,y')=G(u_t,R_ty')+\int_0^t\left(\langle y',v\rangle N_{u_\tau}(R_\tau y')+\langle R_\tau^{-1}C_{u_\tau}R_\tau v,y'\rangle\right)d\tau .
```

Here $`G(u_t,R_ty')\ge E_0-\frac\Lambda2|y'-y_t|^2`$. For $`0\le\tau\le t`$ we have $`N_{u_\tau}(R_\tau y')=N_{u_t}(x_t)+O(t)=\nu_i(u_t)+O(t)=\nu_i+O(t)`$ and $`R_\tau^{-1}C_{u_\tau}R_\tau v=-\nu_jv+\tau\dot Cv+o(t)`$. With (a) and (b) the integrand is

```math
\nu_i\langle y',v\rangle-\nu_j\langle y',v\rangle+\tau\langle\dot Cv,y_t\rangle+o(t)=\mu(t\sigma(y_t)+\delta)-\tau\mu\sigma(y_t)+o(t).
```

Therefore

```math
0\ge-\frac\Lambda2\delta^2+\mu t\delta+\frac{\mu t^2}2\sigma(y_t)+o(t^2)=\frac{t^2}2\left(\frac{\mu^2}\Lambda+\mu\sigma(y_t)\right)+o(t^2).
```

So $`\mu\sigma(R_t^{-1}x)\le-\mu^2/\Lambda+o(1)`$ as $`t\to0`$, uniformly for all $`x\in X_{u_t}\cap P_i(u_t)V_{u_t}`$. By Lemma 5 the origin is a convex combination of such points $`x`$. Since $`\sigma`$ is linear, this gives $`0\le-\mu^2/\Lambda+o(1)`$, a contradiction. ∎

## 4. A first-order equation

For $`u\in S`$ let $`\Gamma_u\subset O(V_u)`$ be the group of all orthogonal maps that preserve $`g_u`$. It is closed and contains $`G_u`$, so it is irreducible. For $`A\in\mathfrak{so}(V_u)`$ and a $`C^1`$ function $`f`$ on $`S_u`$ let $`L_Af(x)=\frac d{dt}f(e^{tA}x)|_{t=0}`$.

Groups $`\Gamma_u`$ and $`\Gamma_{u'}`$ are said to be of the same type if an isometry $`V_u\to V_{u'}`$ carries one to the other. Let $`U`$ be the set of all $`u\in S`$ such that $`\Gamma_{u'}`$ has the same type as $`\Gamma_u`$ for all $`u'`$ near $`u`$. The set $`U`$ is open.

**Lemma 7.** *The set $`U`$ is dense in $`S`$. For every $`u\in U`$ there is a linear map $`A:V_u\to\mathfrak{so}(V_u)`$ such that for every $`v\in V_u`$ the function*

```math
\chi_v(x)=\langle N_u(x)x+C_ux,\,v\rangle+L_{A(v)}g_u(x),\qquad x\in S_u,
```

*is $`\Gamma_u`$-invariant.*

*Proof.* We use a theorem of Montgomery and Zippin. *Let $`H`$ be a closed subgroup of a compact Lie group $`Q`$ and let $`Z`$ be a neighbourhood of the identity. Then $`H`$ has a neighbourhood $`Y`$ in $`Q`$ such that every closed subgroup $`H'\subset Y`$ satisfies $`a^{-1}H'a\subset H`$ for some $`a\in Z`$.*

Fix $`u\in S`$ and put $`V=V_u`$, $`f=g_u`$, $`H=\Gamma_u`$. For $`u'\in S`$ near $`u`$ let $`R:V\to V_{u'}`$ be the rotation along the shortest great circle from $`u`$ to $`u'`$, and let $`\varphi_{u'}=g_{u'}\circ R`$, a function on $`S_u`$. Its symmetry group $`R^{-1}\Gamma_{u'}R`$ lies in any given neighbourhood of $`H`$ if $`u'`$ is close to $`u`$, because $`\varphi_{u'}\to f`$ uniformly. So $`R^{-1}\Gamma_{u'}R`$ is conjugate to a subgroup of $`H`$.

*Density.* Let $`W\subset S`$ be open and not empty. Choose $`u\in W`$ for which first the dimension and then the number of components of $`\Gamma_u`$ is as small as possible. For $`u'`$ near $`u`$ the group $`\Gamma_{u'}`$ has the type of a closed subgroup of $`\Gamma_u`$, and by the choice of $`u`$ it has the same dimension and number of components. So it has the type of $`\Gamma_u`$, and $`u\in U`$.

*The equation.* Let $`u\in U`$, let $`v\in V`$ be a unit vector and let $`\varphi_t=\varphi_{u_t}`$ with $`u_t=R_tu`$. By Lemma 2, $`\varphi_t=f+t\dot\varphi+o(t)`$ uniformly on $`S_u`$ with $`\dot\varphi(x)=-\langle N_u(x)x+C_ux,v\rangle`$. Also $`\varphi_t\to f`$ in $`C^1`$. For small $`t`$ there is an $`a_t\in O(V)`$ with $`a_t\to1`$ such that $`a_tHa_t^{-1}`$ is the symmetry group of $`\varphi_t`$. Here equality holds because the two groups have the same dimension and number of components. So $`\varphi_t\circ a_t`$ is $`H`$-invariant.

Let $`N(H)`$ be the normaliser of $`H`$ in $`O(V)`$, let $`\mathfrak n`$ be its Lie algebra and $`\mathfrak n^\perp`$ a complement of $`\mathfrak n`$ in $`\mathfrak{so}(V)`$. For small $`t`$ we can write $`a_t^{-1}=n_te^{\xi_t}`$ with $`n_t\in N(H)`$, $`\xi_t\in\mathfrak n^\perp`$ and $`\xi_t\to0`$. Then $`\varphi_t\circ e^{-\xi_t}=(\varphi_t\circ a_t)\circ n_t`$ is $`H`$-invariant.

For a continuous function $`\Phi`$ on $`S_u`$ let $`Q\Phi=\Phi-\int_H\Phi\circ h\,dh`$. So $`Q\Phi=0`$ if and only if $`\Phi`$ is $`H`$-invariant. We have $`\varphi_t-\varphi_t\circ e^{-\xi_t}=L_{\xi_t}f+o(|\xi_t|)`$ uniformly, since $`\varphi_t\to f`$ in $`C^1`$. Applying $`Q`$ gives

```math
t\,Q\dot\varphi+o(t)=Q(\varphi_t-f)=Q\varphi_t=QL_{\xi_t}f+o(|\xi_t|).
```

*The map $`\xi\mapsto QL_\xi f`$ is injective on $`\mathfrak n^\perp`$.* Suppose that $`L_\xi f`$ is $`H`$-invariant. For $`h\in H`$ we have $`(L_\xi f)\circ h=L_{h^{-1}\xi h}f`$, because $`f\circ h=f`$. So $`L_{h^{-1}\xi h-\xi}f=0`$, and $`h^{-1}\xi h-\xi`$ belongs to the Lie algebra $`\mathfrak h`$ of $`H=\Gamma_u`$. So the vector field $`k\mapsto(\xi-k\xi k^{-1})k`$ on $`O(V)`$ is tangent to $`H`$ at the points of $`H`$. Its flow is $`k\mapsto e^{s\xi}ke^{-s\xi}`$. Hence $`e^{s\xi}\in N(H)`$ for all $`s`$, and $`\xi\in\mathfrak n\cap\mathfrak n^\perp=0`$.

By injectivity $`|\xi_t|\le\mathrm{const}\cdot\|QL_{\xi_t}f\|`$, so $`|\xi_t|=O(t)`$. Let $`A(v)`$ be a limit point of $`\xi_t/t`$ as $`t\to0`$. Then $`QL_{A(v)}f=Q\dot\varphi`$, and $`\chi_v=L_{A(v)}f-\dot\varphi`$ is $`H`$-invariant. By injectivity $`A(v)`$ is the only element of $`\mathfrak n^\perp`$ with this property. Since $`\dot\varphi`$ is the restriction to unit vectors of a function that is linear in $`v`$, the map $`A`$ extends to a linear map on $`V`$. ∎

## 5. The simplex case

**Proposition 8.** *Let $`u\in U`$ with $`g_u\ne0`$, and let $`E`$ be differentiable at $`u`$. Then $`\nabla E(u)=0`$.*

*Proof.* Suppose that $`w=-\nabla E(u)\ne0`$. Write $`V=V_u`$, $`f=g_u`$, $`H=\Gamma_u`$, $`N=N_u`$ and $`C=C_u`$. The set $`X_u`$ is $`H`$-invariant. Let $`O\subset X_u`$ be an orbit of $`H`$. By Lemma 4,

```math
N(y)y+Cy=w\qquad(y\in O).\tag{1}
```

**Step 1. The orbit $`O`$ is the set of vertices of a regular simplex.** Apply (1) to $`hy`$ and multiply by $`h^{-1}`$. This gives $`N(hy)y+h^{-1}Chy=h^{-1}w`$ for $`h\in H`$. The vectors $`h^{-1}w`$ span $`V`$. Taking linear combinations, we find for every $`p\in V`$ a function $`N_p`$ on $`O`$ and a symmetric operator $`C_p`$ with $`N_p(y)y+C_py=p`$ for all $`y\in O`$. The symmetry of $`C_p`$ gives

```math
(N_p(y)-N_p(x))\langle x,y\rangle=\langle p,x-y\rangle\qquad(x,y\in O).\tag{2}
```

If $`x\ne y`$, then $`\langle x,y\rangle\ne0`$, since otherwise $`\langle p,x-y\rangle=0`$ for all $`p`$. For distinct points $`x,y,z\in O`$ divide by the inner products and add. The result holds for all $`p`$, so

```math
\frac{x-y}{\langle x,y\rangle}+\frac{y-z}{\langle y,z\rangle}+\frac{z-x}{\langle z,x\rangle}=0 .
```

Three distinct points of a sphere are not on a line, so $`x-y`$ and $`y-z`$ are linearly independent. Together with $`(x-y)+(y-z)+(z-x)=0`$ this implies $`\langle x,y\rangle=\langle y,z\rangle=\langle z,x\rangle`$. The set $`O`$ spans $`V`$, so it has at least three points, and all inner products of distinct points of $`O`$ are equal. Then $`O`$ is finite, since an infinite subset of the sphere contains distinct points with inner products arbitrarily close to 1. The sum of the points of $`O`$ is fixed by $`H`$, so it is 0. Hence the points are the vertices $`x_0,\dots,x_m`$ of a regular simplex, with $`\langle x_i,x_j\rangle=-\frac1m`$ for $`i\ne j`$.

The group $`H`$ is finite and acts faithfully and transitively on the vertices. We also write $`h`$ for the permutation with $`hx_i=x_{h(i)}`$. Put $`N_i=N(x_i)`$. By (2) with $`p=w`$ the numbers $`N_i`$ are not all equal. The space $`\mathbb R^{m+1}`$ with the permutation action of $`H`$ is the sum of the constant vectors and a copy of $`V`$. Since $`V`$ is irreducible, the vectors $`(N_{h(i)})_i`$ with $`h\in H`$ and the constant vectors span $`\mathbb R^{m+1}`$.

**Step 2. An equation at the vertices.** Let $`H_i`$ be the stabiliser of $`x_i`$. Let $`T_i=x_i^\perp\subset V`$ and let $`\Pi_i`$ be the orthogonal projection of $`V`$ to $`T_i`$. We prove the following claim. There are symmetric operators $`B_i`$ on $`T_i`$ with $`B_{h(i)}=hB_ih^{-1}`$ for $`h\in H`$, and for every $`\nu\in\mathbb R^{m+1}`$ there is a linear map $`A^\nu:V\to\mathfrak{so}(V)`$ such that for all distinct $`i,j,k`$

```math
B_iA^\nu(x_j-x_k)x_i=-(\nu_i-\nu_j)\Pi_ix_j+(\nu_i-\nu_k)\Pi_ix_k+\gamma,\tag{3}
```

where $`\gamma\in T_i`$ is a vector fixed by $`H_i`$ that depends on $`i,j,k`$ and $`\nu`$.

Let $`k_\varepsilon\ge0`$ be a smooth function such that $`\int_{S_u}k_\varepsilon(\langle x,y\rangle)dy=1`$, such that $`k_\varepsilon(\langle x,y\rangle)=0`$ for $`|x-y|\ge\varepsilon`$, and such that $`|k_\varepsilon'|\le\mathrm{const}\cdot\varepsilon^{-m-1}`$. For a continuous function $`\Phi`$ on $`S_u`$ let $`\Phi^\varepsilon(x)=\int_{S_u}k_\varepsilon(\langle x,y\rangle)\Phi(y)\,dy`$. This function is smooth, and the operation commutes with $`O(V)`$ and with $`L_A`$. We apply it to the equation of Lemma 7 and differentiate at $`x=x_i`$ in a direction $`s\in T_i`$, for $`v\in T_i`$.

- Let $`\Phi(y)=N(y)\langle y,v\rangle`$. The derivative of $`\Phi^\varepsilon`$ is $`\int k'_\varepsilon(\langle x,y\rangle)\langle s,y\rangle\langle y,v\rangle N(y)\,dy`$. If $`N(y)`$ is replaced by $`N(x)`$, the integral becomes $`\theta_\varepsilon N(x)\langle s,v\rangle`$, where $`\int k_\varepsilon(\langle x,y\rangle)y\,dy=\theta_\varepsilon x`$ and $`\theta_\varepsilon\to1`$. The error is at most $`\mathrm{const}\cdot\varepsilon^{-m-1}\cdot\varepsilon\cdot\varepsilon\cdot\varepsilon\cdot\varepsilon^{m-1}`$, since $`N`$ is Lipschitz and $`s,v\perp x`$. So the derivative tends to $`N_i\langle s,v\rangle`$.
- For $`\Phi(y)=\langle Cy,v\rangle`$ the derivative is $`\theta_\varepsilon\langle s,Cv\rangle`$, which tends to $`\langle s,Cv\rangle`$.
- For $`\Phi=L_{A(v)}f`$ we have $`\Phi^\varepsilon=L_{A(v)}f^\varepsilon`$. Its derivative is $`\langle B_i^\varepsilon A(v)x_i,s\rangle+O(|\nabla f^\varepsilon(x_i)|)`$, where $`B_i^\varepsilon`$ is the Hessian of $`f^\varepsilon`$ at $`x_i`$. The gradient $`\nabla f^\varepsilon(x_i)`$ tends to $`\nabla f(x_i)=0`$, because $`x_i`$ is a maximum point of $`f`$. The Hessians $`B_i^\varepsilon`$ are bounded. Indeed, for a one-parameter group $`\rho_t`$ of rotations we have $`f^\varepsilon\circ\rho_t+f^\varepsilon\circ\rho_{-t}-2f^\varepsilon=(f\circ\rho_t+f\circ\rho_{-t}-2f)^\varepsilon=O(t^2)`$ uniformly in $`\varepsilon`$, since $`f`$ is of class $`C^{1,1}`$. So for a sequence $`\varepsilon\to0`$ the operators $`B_i^\varepsilon`$ converge to operators $`B_i`$ for all $`i`$. Since $`f^\varepsilon`$ is $`H`$-invariant, $`B_{h(i)}=hB_ih^{-1}`$.
- The function $`\chi_v^\varepsilon`$ is smooth and $`H`$-invariant, so its gradient at $`x_i`$ is fixed by $`H_i`$. By the previous items these gradients converge along the sequence.

Therefore $`\Pi_i(N_iv+Cv)+B_iA(v)x_i`$ is fixed by $`H_i`$ for every $`v\in T_i`$. The vector $`v=x_j-x_k`$ belongs to $`T_i`$. By (1), $`N_iv+Cv=(N_i-N_j)x_j-(N_i-N_k)x_k`$. This proves (3) for $`\nu=(N_i)_i`$ with $`A^\nu=A`$. Apply this case to $`h(i),h(j),h(k)`$ and multiply by $`h^{-1}`$. This gives (3) for $`\nu=(N_{h(i)})_i`$ with $`A^\nu(v)=h^{-1}A(hv)h`$. For constant $`\nu`$ equation (3) holds with $`A^\nu=0`$. Both sides of (3) are linear in $`(\nu,A^\nu,\gamma)`$, so by the last statement of Step 1 it holds for all $`\nu`$.

**Step 3. Orbits of $`H`$ on pairs.** The symmetric operators on $`\mathbb R^{m+1}`$ that commute with $`H`$ form a space of dimension 2, because $`\mathbb R^{m+1}`$ is the sum of the trivial representation and the nontrivial irreducible representation $`V`$. This dimension is also the number of classes of $`H`$-orbits on ordered pairs $`(i,l)`$, if an orbit is identified with its transpose. The diagonal is one of them. So there are two possibilities.

- (A) $`H`$ is transitive on the ordered pairs $`(i,l)`$ with $`i\ne l`$.
- (B) The ordered pairs with $`i\ne l`$ form two orbits, and $`(i,l)\mapsto(l,i)`$ exchanges them.

Every $`t\in V`$ is uniquely of the form $`t=\sum_{l\ne i}t_lx_l`$, and $`t\in T_i`$ if and only if $`\sum_lt_l=0`$.

**Step 4. Case (A) is impossible.** Here $`H_i`$ is transitive on the indices $`l\ne i`$. So 0 is the only vector of $`T_i`$ that is fixed by $`H_i`$, and $`\gamma=0`$ in (3). Let $`e_j`$ denote the unit vector of $`\mathbb R^{m+1}`$ with index $`j`$. For $`\nu=e_j`$ equation (3) gives $`B_iA^\nu(x_j-x_k)x_i=\Pi_ix_j`$. The vectors $`\Pi_ix_j`$ span $`T_i`$, so $`B_i`$ is invertible. Put

```math
\beta^i_{jl}=\langle B_i^{-1}\Pi_ix_j,\Pi_ix_l\rangle\qquad(j,l\ne i).
```

Then $`\beta^i_{jl}=\beta^i_{lj}`$, $`\sum_{l\ne i}\beta^i_{jl}=0`$ and $`\beta^{h(i)}_{h(j)h(l)}=\beta^i_{jl}`$. Let $`i,j,k,l`$ be distinct. This is possible because $`m+1\ge4`$. By (3),

```math
\langle A^\nu(x_j-x_k)x_i,x_l\rangle=-(\nu_i-\nu_j)\beta^i_{jl}+(\nu_i-\nu_k)\beta^i_{kl}.
```

The operator $`A^\nu(x_j-x_k)`$ is skew. So the sum of this expression and the one with $`i`$ and $`l`$ exchanged is 0. For $`\nu=e_i`$ we get $`\beta^i_{jl}=\beta^i_{kl}`$, and for $`\nu=e_j`$ we get $`\beta^i_{jl}+\beta^l_{ji}=0`$. By the first equation and symmetry all numbers $`\beta^i_{jl}`$ with $`i`$ fixed and $`j\ne l`$ are equal. By transitivity their common value does not depend on $`i`$. By the second equation it is 0. Since $`\sum_{l\ne i}\beta^i_{jl}=0`$, also $`\beta^i_{jj}=0`$. So $`B_i^{-1}=0`$ on $`T_i\ne0`$, a contradiction.

**Step 5. Case (B) is impossible.** Let $`\epsilon_{il}=1`$ if $`(i,l)`$ belongs to the first orbit and $`\epsilon_{il}=-1`$ if it belongs to the second. So $`\epsilon_{li}=-\epsilon_{il}`$. By transitivity the number of $`l`$ with $`\epsilon_{il}=1`$ does not depend on $`i`$. The two orbits have the same size, so this number is $`d=m/2`$. The order of $`H`$ is odd, because an element of order 2 would exchange two indices. The first orbit has $`(2d+1)d`$ elements, and this number divides $`|H|`$. So $`d`$ is odd, and $`m\ge3`$ gives $`d\ge3`$.

For fixed $`i`$ let $`L^\pm_i=\{l:\epsilon_{il}=\pm1\}`$. These are the orbits of $`H_i`$ on the indices $`l\ne i`$. The vectors of $`T_i`$ fixed by $`H_i`$ are the multiples of $`s_i=\sum_{l\ne i}\epsilon_{il}x_l`$. We have

```math
\langle s_i,x_l\rangle=\frac{m+1}m\epsilon_{il}\quad(l\ne i),\qquad|s_i|^2=m+1 .
```

Let $`T_i'`$ be the orthogonal complement of $`s_i`$ in $`T_i`$ and let $`y_{il}`$ be the orthogonal projection of $`x_l`$ to $`T_i'`$. The operator $`B_i`$ commutes with $`H_i`$, so it preserves the line of $`s_i`$ and the space $`T_i'`$. Let $`B_i'`$ be its restriction to $`T'_i`$. The projection of (3) to $`T_i'`$ is

```math
B_i'(A^\nu(x_j-x_k)x_i)'=-(\nu_i-\nu_j)y_{ij}+(\nu_i-\nu_k)y_{ik}.
```

As in Step 4, $`B_i'`$ is invertible. Put $`\beta^i_{jl}=\langle B_i'^{-1}y_{ij},y_{il}\rangle`$. This is symmetric in $`j,l`$ and invariant under $`H`$. The vector $`\sum_{l\in L_i^\pm}x_l`$ is fixed by $`H_i`$, so its projection to $`T_i'`$ is 0 and

```math
\sum_{l\in L_i^+}\beta^i_{jl}=0,\qquad\sum_{l\in L_i^-}\beta^i_{jl}=0 .\tag{4}
```

Fix $`j,k`$ and $`\nu`$ and let $`\alpha_i=\langle A^\nu(x_j-x_k)x_i,s_i\rangle`$. For $`l\ne i,j,k`$,

```math
\langle A^\nu(x_j-x_k)x_i,x_l\rangle=\frac{\epsilon_{il}}m\alpha_i-(\nu_i-\nu_j)\beta^i_{jl}+(\nu_i-\nu_k)\beta^i_{kl}.
```

Since $`A^\nu(x_j-x_k)`$ is skew, for all $`i\ne l`$ outside $`\{j,k\}`$

```math
\frac{\epsilon_{il}}m(\alpha_i-\alpha_l)-(\nu_i-\nu_j)\beta^i_{jl}+(\nu_i-\nu_k)\beta^i_{kl}-(\nu_l-\nu_j)\beta^l_{ji}+(\nu_l-\nu_k)\beta^l_{ki}=0.\tag{5}
```

*First let $`\nu=e_i`$ for an index $`i\ne j,k`$.* Equation (5) for two indices outside $`\{i,j,k\}`$ shows that $`\alpha_l`$ has the same value for all $`l`$ outside $`\{i,j,k\}`$. Then (5) for $`i`$ and $`l`$ gives a number $`\kappa`$, which depends on $`i,j,k`$, with

```math
\beta^i_{jl}-\beta^i_{kl}=\epsilon_{il}\kappa\qquad(l\ne i,j,k).
```

Let $`j,k\in L_i^+`$. The sum over $`l\in L_i^-`$ and (4) give $`\kappa=0`$. In the same way $`\kappa=0`$ for $`j,k\in L_i^-`$. So $`\beta^i_{jl}=\beta^i_{kl}`$ whenever $`j,k`$ are in the same set $`L_i^\pm`$ and $`l\ne i,j,k`$. With (4) it follows that $`\beta^i_{jl}=0`$ if $`j`$ and $`l`$ are in different sets. If $`j\ne l`$ are both in $`L_i^+`$, then $`\beta^i_{jl}`$ is a number $`p`$, and if both are in $`L_i^-`$, it is a number $`q`$. By the invariance under $`H`$ the numbers $`p`$ and $`q`$ do not depend on $`i`$.

*Now let $`\nu=e_j`$.* Equation (5) becomes $`\alpha_i-\alpha_l=-m\,\epsilon_{il}(\beta^i_{jl}+\beta^l_{ji})`$. Choose $`k`$ with $`\epsilon_{kj}=-1`$. The set $`\{i:\epsilon_{ij}=1\}`$ has $`d\ge3`$ elements and does not contain $`k`$. Let $`i\ne l`$ be in this set. If $`\epsilon_{il}=1`$, then $`j,l\in L_i^+`$ and $`\beta^i_{jl}=p`$, while $`j\in L_l^+`$ and $`i\in L_l^-`$, so $`\beta^l_{ji}=0`$. If $`\epsilon_{il}=-1`$, the roles are exchanged. In both cases $`\alpha_i-\alpha_l=-m\,\epsilon_{il}\,p`$. Take three elements $`i,l,i'`$ of the set and add the three equations around the triangle. The result is $`0=-mp(\epsilon_{il}+\epsilon_{li'}+\epsilon_{i'i})`$. The sum of three signs is not 0, so $`p=0`$. With the set $`\{i:\epsilon_{ij}=-1\}`$ and $`\epsilon_{kj}=1`$ the same argument gives $`q=0`$.

So $`\beta^i_{jl}=0`$ for $`j\ne l`$, and by (4) also $`\beta^i_{jj}=0`$. The vectors $`y_{ij}`$ span $`T_i'`$, so $`B_i'^{-1}=0`$. This is a contradiction, since $`T_i'`$ has dimension $`m-2\gt0`$. ∎

## 6. End of the proof

Let $`U_0`$ be the set of all $`u\in U`$ with $`g_u=0`$, and let $`U_1=U\setminus U_0`$. If $`\Gamma_u=O(V_u)`$, then $`g_u`$ is constant and odd, so it is 0. So $`u\in U_0`$ if and only if $`u\in U`$ and $`\Gamma_u=O(V_u)`$. By the definition of $`U`$ both $`U_0`$ and $`U_1`$ are open.

Let $`u\in U_0`$. Then $`E=0`$ near $`u`$, and Proposition 6 shows that $`C_u`$ is a multiple of the identity.

The function $`E`$ is Lipschitz, so it is differentiable almost everywhere. By Proposition 8 its gradient is 0 almost everywhere on $`U_1`$. So $`E`$ is locally constant on $`U_1`$, and Proposition 6 shows that $`C_u`$ is a multiple of the identity for every $`u\in U_1`$.

The set $`U=U_0\cup U_1`$ is dense in $`S`$ by Lemma 7. By Lemma 3, $`g(x)=\langle b,x\rangle`$ for some $`b\in\mathbb R^n`$. So $`h_K(x)=r+\langle b,x\rangle`$ on $`S`$, and $`K`$ is the ball of radius $`r`$ with centre $`b`$. ∎

## 7. Remarks

1. The hypothesis $`j\ge3`$ is used only in Steps 4 and 5 of Section 5, where four different vertices are needed. For $`j=2`$ the body with support function $`1+\varepsilon x_1x_2x_3`$ of Myroshnychenko, Ryabogin and Saroglou has $`\nabla E\ne0`$ at some $`u`$, and the simplex is the equilateral triangle.
2. The 2016 paper asks in Question 4.6 whether a convex body in $`\mathbb R^n`$, $`n\ge3`$, is a ball if all its projections are translates of completely symmetric sets. The answer is no for $`n=3`$ by the example above and yes for $`n\ge4`$ by Theorem 1.
3. Sections 2 to 6 prove more generally the following. Let $`n\ge4`$ and let $`g`$ be an odd function of class $`C^{1,1}`$ on $`S^{n-1}`$. Suppose that for every $`u`$ the restriction of $`g`$ to $`S\cap u^\perp`$ is the sum of a linear function and a function that is invariant under an irreducible group. Then $`g`$ is linear.

## Sources

- S. Myroshnychenko, D. Ryabogin and C. Saroglou, *On convex bodies with rotationally symmetric planar projections*, [arXiv:2609.27192v1](https://arxiv.org/abs/2609.27192v1). Question 1.1 and Theorems 1.2 and 5.4.
- S. Myroshnychenko, D. Ryabogin and C. Saroglou, *Star bodies with completely symmetric sections*, [International Mathematics Research Notices](https://doi.org/10.1093/imrn/rnx211), [arXiv:1611.09443](https://arxiv.org/abs/1611.09443). Theorem 1.9, Question 4.6 and Remark 4.7.
- D. Montgomery and L. Zippin, [*A theorem on Lie groups*](https://doi.org/10.1090/S0002-9904-1942-07699-3), Bulletin of the American Mathematical Society 48 (1942), 448–452. The form used here is also stated in H. Fausk and B. Oliver, [*Continuity of π-perfection for compact Lie groups*](https://www.math.univ-paris13.fr/~bobol/pperfect.pdf#page=3).
- H. Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge University Press, 1996. Injectivity of the spherical Radon transform on even functions.
