# Paths of finite length to the boundary of a finely open set

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Brelot and Choquet proved in 1951 that the boundary points of an open set $`U\subset\mathbb R^n`$ that can be reached from the inside by paths of finite length carry the whole harmonic measure [BC]. T. Lyons and B. Øksendal asked whether the same is true for finely open sets and the Keldysh measure ([Problem 7.50 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=176)). We show that the answer is yes.

Let $`n\ge2`$. The *fine topology* is the coarsest topology on $`\mathbb R^n`$ for which all superharmonic functions are continuous. Let $`V\subset\mathbb R^n`$ be finely open with a complement that is not polar, and let $`x\in V`$. The *Keldysh measure* $`\mu_x`$ is the measure obtained by sweeping the unit mass at $`x`$ onto $`\mathbb R^n\setminus V`$. In terms of a Brownian motion $`W`$ that starts at $`x`$, it is the law of $`W_T`$ on $`\{T\lt\infty\}`$, where $`T=\inf\{s\gt0:W_s\notin V\}`$. If $`V`$ is the fine interior of a compact set $`K`$, this is the usual Keldysh measure of $`K`$, because $`\mathbb R^n\setminus K`$ and its fine closure have the same swept measures. If $`V`$ is open, it is the harmonic measure.

We say that $`y\notin V`$ is *accessible from $`x`$* if there is a continuous path $`\gamma:[0,1]\to\mathbb R^n`$ of finite length with $`\gamma(0)=x`$, $`\gamma(1)=y`$ and $`\gamma(s)\in V`$ for $`0\le s\lt1`$.

**Theorem.** The set of all points that are not accessible from $`x`$ has outer measure $`0`$ for $`\mu_x`$. If $`V`$ lies in a ball of radius $`R`$, then there is a random path of this kind whose end has the law $`\mu_x`$ and whose length has a mean value of at most $`C_nR`$, where $`C_n`$ depends only on $`n`$.

For continuous paths without a bound on the length, the first statement is due to Eremenko, Fuglede and Sodin [EFS, Lemma 3]. There one can use the Brownian path itself, which has infinite length.

**Idea.** For a smooth domain, almost all gradient lines of the Green function (Green lines) have finite length, and their ends have the harmonic measure as their law. We approximate $`V`$ by smooth domains and take a limit of their Green lines. Two properties are needed for the limit path. It must not touch the complement of $`V`$ before its end, and this follows from the fact that the part of a Green line on which the Green function is smaller than $`t`$ is short, uniformly in the domain. It must also avoid a certain polar set, and this follows from an $`L^2`$ bound.

**Reduction to bounded sets.** It is enough to prove the theorem for bounded sets $`V`$. Indeed, let $`V`$ be arbitrary, let $`N`$ be the set of points that are not accessible, $`r\gt|x|`$ and $`V_r=V\cap\{|z|\lt r\}`$. The hitting time of the complement of $`V_r`$ is the minimum of $`T`$ and the exit time $`\tau_r`$ from the ball. A point $`y\notin V`$ with $`|y|\lt r`$ that is accessible for $`V_r`$ is accessible for $`V`$. Let $`\mu_{x,r}`$ be the Keldysh measure of $`V_r`$. By the theorem for $`V_r`$ there is a Borel set $`N_r`$ with $`\mu_{x,r}(N_r)=0`$ that contains $`N\cap\{|y|\lt r\}`$. Then $`N\subset N_r\cup\{|y|\ge r\}`$. If $`T\lt\infty`$ and $`W_T`$ is in the set on the right, then either $`T\lt\tau_r`$ and $`W_T\in N_r`$, which has probability $`0`$, or $`\tau_r\le T\lt\infty`$. So the outer measure of $`N`$ is at most $`\mathbf P(\tau_r\le T\lt\infty)`$, which tends to $`0`$ as $`r\to\infty`$.

**Notation.** From now on $`V`$ lies in a ball of radius $`R`$, and $`B`$ is the open ball with the same centre and the radius $`2R`$. Let $`E=B\setminus V`$, and let $`T_A=\inf\{s\gt0:W_s\in A\}`$ be the hitting time of a set $`A`$. A path from $`x`$ has to cross the shell between the two spheres before it leaves $`B`$. So $`T=T_E`$ is smaller than the exit time $`\tau_B`$ from $`B`$. For a domain $`D\subset B`$ the Green function $`G_D`$ is normalised by $`-\Delta G_D(x,\cdot)=\delta_x`$. We write $`\ell(\gamma)`$ for the length of a path, $`|A|`$ for Lebesgue measure, and $`C`$ for constants that depend only on $`n`$. A Borel function $`\rho\ge0`$ has the path integral $`\int_\gamma\rho\,ds`$ with respect to arc length.

## 1. Green lines of a smooth domain

Let $`D\subset B`$ be a bounded domain with smooth boundary, $`x\in D`$ and $`g=G_D(x,\cdot)`$. The function $`g`$ is smooth in $`\overline D\setminus\{x\}`$, and $`|\nabla g|\gt0`$ on $`\partial D`$. The harmonic measure is $`d\omega=|\nabla g|\,dS`$ on $`\partial D`$.

**Lemma 1.** For $`\omega`$-almost every $`y\in\partial D`$ the solution of $`\dot z=\nabla g(z)`$ with $`z(0)=y`$ reaches $`x`$ in finite time. Let $`\gamma_y`$ be its path, traversed from $`x`$ to $`y`$. Then $`g`$ is strictly decreasing along $`\gamma_y`$, and for all Borel functions $`\rho\ge0`$ and all $`t\gt0`$

```math
\int_{\partial D}\int_{\gamma_y\cap\{g\lt t\}}\rho\,ds\,d\omega(y)\le t^{1/2}\Bigl(\int_D\rho^2\,dz\Bigr)^{1/2}. \tag{1}
```

*Proof.* Let $`\Phi_s`$ be the flow of $`\nabla g`$. Near $`x`$ the field $`\nabla g`$ is the sum of a radial field of size $`c_n|z-x|^{1-n}`$ that points to $`x`$ and a bounded field. So there is a ball $`B_0`$ around $`x`$ such that every orbit that enters $`B_0`$ reaches $`x`$ in finite time and has finite length in $`B_0`$. Consider an orbit that starts in $`\overline D\setminus\{x\}`$ and never enters $`B_0`$. It exists for all times $`s\ge0`$ and stays in the compact set $`Q=\overline D\setminus B_0`$. As $`g`$ is bounded on $`Q`$, the integral $`\int_0^\infty|\nabla g(\Phi_s)|^2ds`$ is finite. The integrand is uniformly continuous in $`s`$, so it tends to $`0`$, and the distance of $`\Phi_s`$ from the set $`Z=\{z\in Q:\nabla g(z)=0\}`$ tends to $`0`$. The set $`Z`$ is compact and does not meet $`\partial D`$. It has measure $`0`$ because $`|\nabla g|^2`$ is real analytic in the connected set $`D\setminus\{x\}`$ and not identically $`0`$.

Let $`S\subset D`$ be the set of starting points in $`D\setminus\{x\}`$ of such orbits. It is closed in $`D\setminus\{x\}`$, and $`\Phi_s(S)\subset S`$ for $`s\ge0`$. As $`\Delta g=0`$, the flow preserves the volume. For $`\varepsilon\gt0`$ let $`Z_\varepsilon`$ be the $`\varepsilon`$-neighbourhood of $`Z`$. Then

```math
|S|=\lim_{s\to\infty}|\{z\in S:\Phi_s(z)\in Z_\varepsilon\}|=\lim_{s\to\infty}|\Phi_s(S)\cap Z_\varepsilon|\le|Z_\varepsilon| .
```

As $`\varepsilon\to0`$ we get $`|S|=0`$.

Consider the map $`\Psi(y,s)=\Phi_s(y)`$ for $`y\in\partial D`$ and $`0\lt s\lt s^*(y)`$, where $`s^*(y)\le\infty`$ is the time at which $`x`$ is reached. It is injective, because $`g\gt0`$ in $`D`$ and an orbit can be followed back to its start on $`\{g=0\}`$. Since the flow preserves the volume, the volume element of the image is $`|\nabla g(y)|\,dS(y)\,ds=d\omega(y)\,ds`$. Let $`N_0\subset\partial D`$ be the set of all $`y`$ whose orbit does not reach $`x`$. Then $`\Psi(N_0\times(0,1))\subset S`$, and so $`\omega(N_0)\le|S|=0`$.

Let $`D'`$ be the image of $`\Psi`$. Arc length on an orbit is $`|\nabla g|\,ds`$, and $`\frac d{ds}g(\Phi_s)=|\nabla g|^2`$. Hence the left side of (1) is $`\int_{D'\cap\{g\lt t\}}\rho|\nabla g|\,dz`$, and

```math
\int_{D'\cap\{g\lt t\}}|\nabla g|^2dz=\int_{\partial D}\int_0^{s^*(y)}1_{\{g\lt t\}}\,|\nabla g(\Phi_s(y))|^2\,ds\,d\omega(y)=\int_{\partial D}t\,d\omega=t .
```

The Cauchy–Schwarz inequality gives (1). $`\square`$

Let $`\gamma_D`$ be the random path $`\gamma_y`$, where $`y`$ has the law $`\omega`$. We parametrise it by $`[0,1]`$ with constant speed.

**Lemma 2.** The following holds with bounds that do not depend on $`D`$.

1. $`\mathbf E\,\ell(\gamma_D)\le C R`$.
2. $`\mathbf E\,\ell(\gamma_D\cap\{g\lt t\})\le(t|B|)^{1/2}`$ for $`t\gt0`$.
3. For every $`\varepsilon\gt0`$ there is $`\beta\gt0`$ such that $`\mathbf E\,\ell(\gamma_D\cap O)\le\varepsilon`$ for all open sets $`O\subset B`$ with $`|O|\le\beta`$. The number $`\beta`$ depends on $`\varepsilon`$, $`n`$ and $`R`$.

*Proof.* Part 2 is (1) with $`\rho=1`$. For $`0\lt a\lt t`$ and $`\rho=1_{\{g\ge a\}}`$ we get from (1)

```math
\mathbf E\,\ell(\gamma_D\cap\{a\le g\lt t\})\le\bigl(t\,|\{g\ge a\}|\bigr)^{1/2}. \tag{2}
```

We have $`g\le G_B(x,\cdot)`$. If $`n\ge3`$, then $`G_B(x,z)\le C|z-x|^{2-n}`$, so $`|\{g\ge a\}|\le Ca^{-n/(n-2)}`$. Let $`a_k=2^kR^{2-n}`$ for $`k\ge0`$. By (2) the part with $`a_k\le g\lt a_{k+1}`$ has a mean length of at most

```math
C\bigl(a_k^{1-n/(n-2)}\bigr)^{1/2}=C\,a_k^{-1/(n-2)}=C\,2^{-k/(n-2)}R .
```

If $`n=2`$, then $`G_B(x,z)\le\frac1{2\pi}\log\frac{4R}{|z-x|}`$, so $`|\{g\ge a\}|\le CR^2e^{-4\pi a}`$. The part with $`k\le g\lt k+1`$ has a mean length of at most $`C(k+1)^{1/2}e^{-2\pi k}R`$. In both cases the sum over $`k\ge0`$ converges. Together with part 2 for $`t=R^{2-n}`$ this proves part 1. It also shows that $`\varepsilon(t)=\sup_D\mathbf E\,\ell(\gamma_D\cap\{g\ge t\})`$ tends to $`0`$ as $`t\to\infty`$. By (1) with $`\rho=1_O`$ we have $`\mathbf E\,\ell(\gamma_D\cap O)\le(t|O|)^{1/2}+\varepsilon(t)`$ for all $`t`$, which gives part 3. $`\square`$

## 2. Approximation of $`V`$

Let $`b(E)`$ be the base of $`E`$, that is, the set of all points at which $`E`$ is not thin. We use the following standard facts ([AG, Chapter 7], [D, Part 1, Chapter XI]). The set $`b(E)`$ is a Borel set. Since $`E`$ is finely closed in $`B`$, we have $`b(E)\cap B\subset E`$. The set

```math
Z=E\setminus b(E)
```

is polar. So a Brownian motion does not meet it at positive times, and $`T_E=T_{b(E)\cap B}`$ almost surely for every starting point.

The point $`W_T`$ lies in $`b(E)\cap B`$ almost surely. Indeed, $`T`$ is the hitting time of this set, and $`W_T\in B`$. If $`W_T`$ is not in the set, then there are times $`s\gt T`$ arbitrarily close to $`T`$ at which $`W_s`$ is in it. By the strong Markov property the set is then almost surely not thin at $`W_T`$, so $`W_T\in b(E)`$, a contradiction. Hence $`\mu_x(b(E)\cap B)=1`$, and $`b(E)\cap B`$ does not meet $`V`$.

Let $`u=G_B(x,\cdot)`$. For a Borel set $`A\subset B`$ let $`\widehat R_A`$ be the swept function (balayage) of $`u`$ on $`A`$ in $`B`$. It is superharmonic in $`B`$, increasing in $`A`$, and $`\widehat R_A\le u`$. By Hunt's theorem

```math
\widehat R_A(z)=\mathbf E_z\bigl[u(W_{T_A});\ T_A\lt\tau_B\bigr]\qquad(z\in B). \tag{3}
```

Let $`A_0=b(E)\cap B`$ and

```math
g_\infty=u-\widehat R_{A_0}\ge0\qquad\text{in }B\setminus\{x\}.
```

At each point of $`b(E)\cap B`$ the swept function is equal to $`u`$. As $`x\in V`$, the point $`x`$ is not in $`b(E)`$. Hence

```math
z\in B\setminus\{x\},\ g_\infty(z)\gt0\quad\Longrightarrow\quad z\notin b(E). \tag{4}
```

**Compact sets.** There are compact sets $`F_1\subset F_2\subset\cdots\subset A_0`$ such that $`T_{F_m}`$ decreases to $`T_{A_0}`$ almost surely on $`\{T_{A_0}\lt\infty\}`$, if the Brownian motion starts at $`x`$ and also for almost every starting point in $`B`$. This is a theorem of Hunt [BG, Chapter I, Section 10], applied to the initial law that is the mean of $`\delta_x`$ and the uniform law on $`B`$. Let $`g_m=u-\widehat R_{F_m}`$ in $`B\setminus\{x\}`$. Then $`g_1\ge g_2\ge\cdots\ge g_\infty`$, and

```math
g_m\to g_\infty\quad\text{at every point of }B\setminus\{x\}. \tag{5}
```

Indeed, let $`h=\sup_m\widehat R_{F_m}\le\widehat R_{A_0}`$. This is a superharmonic function, because it is an increasing limit. For almost every $`z\in B`$ we have $`T_{F_m}\downarrow T_{A_0}`$. The paths are continuous, $`u`$ is continuous in $`B`$ with values in $`(0,\infty]`$, and $`T_{F_m}\lt\tau_B`$ for large $`m`$ if $`T_{A_0}\lt\tau_B`$. So Fatou's lemma and (3) give $`h(z)\ge\widehat R_{A_0}(z)`$. Two superharmonic functions that are equal almost everywhere are equal, which proves (5).

The function $`\widehat R_{F_m}`$ is lower semicontinuous. So each $`g_m`$ is upper semicontinuous in $`B\setminus\{x\}`$.

**Smooth domains.** Let $`U_m`$ be the component of $`B\setminus F_m`$ that contains $`x`$. Then $`G_{U_m}(x,\cdot)=g_m`$ in $`U_m\setminus\{x\}`$. If $`W`$ starts at $`x`$, then it leaves $`U_m`$ at the time $`\min(T_{F_m},\tau_B)`$, which tends to $`T_{A_0}=T`$. So the exit points converge to $`W_T`$. We can exhaust $`U_m`$ by smooth domains, and the exit points from these domains converge to the exit point from $`U_m`$. Hence there are domains $`D_m`$ with smooth boundary, $`x\in D_m`$ and $`\overline{D_m}\subset U_m`$, such that the harmonic measures of $`D_m`$ at $`x`$ converge weakly to $`\mu_x`$. We have

```math
G_{D_m}(x,z)\le g_m(z)\le g_l(z)\qquad(z\in D_m\setminus\{x\},\ l\le m). \tag{6}
```

## 3. The limit path does not touch $`b(E)`$ before its end

Let $`\gamma_m=\gamma_{D_m}`$ be the random path from Section 1. Let $`\ell_m`$ be its length, and let $`\lambda_{m,k}`$ be the length of its part in $`\{G_{D_m}(x,\cdot)\lt2^{-k}\}`$, for $`k\ge0`$. This is a final piece of the path, because $`G_{D_m}(x,\cdot)`$ is decreasing along the path. By Lemma 2

```math
\mathbf E\,\ell_m\le CR,\qquad\mathbf E\,\lambda_{m,k}\le(2^{-k}|B|)^{1/2}. \tag{7}
```

Paths in $`\overline B`$ that start at $`x`$ and have a constant speed of at most $`L`$ form a relatively compact set in $`C([0,1],\mathbb R^n)`$. So the laws of $`(\gamma_m,\ell_m,(\lambda_{m,k})_{k\ge0})`$ are tight. After passing to a subsequence we may assume, by Skorokhod's theorem, that all these variables are defined on the probability space $`[0,1]`$ with Lebesgue measure, and that almost surely, as $`m\to\infty`$,

```math
\gamma_m\to\gamma\ \text{uniformly},\qquad\ell_m\to\ell_\infty\lt\infty,\qquad\lambda_{m,k}\to\lambda_k\quad(k\ge0).
```

The path $`\gamma`$ starts at $`x`$ and is Lipschitz with the constant $`\ell_\infty`$. So its length is at most $`\ell_\infty`$, and $`\mathbf E\,\ell(\gamma)\le CR`$ by Fatou's lemma. Its end $`\gamma(1)`$ has the law $`\mu_x`$. As $`\mu_x(\{x\})=0`$, we have $`\ell_\infty\gt0`$ almost surely. The numbers $`\lambda_k`$ decrease in $`k`$, and $`\mathbf E\lambda_k\to0`$ by (7). So $`\lambda_k\to0`$ almost surely.

**Lemma 3.** Almost surely $`\gamma(s)\in B\setminus b(E)`$ for all $`0\le s\lt1`$.

*Proof.* We fix an outcome for which all the statements above hold. Let $`0\le s\lt1`$ and $`\gamma(s)\ne x`$. Choose $`k`$ with $`\lambda_k\lt(1-s)\ell_\infty`$. Then $`\lambda_{m,k}\lt(1-s)\ell_m`$ for all large $`m`$. The piece of $`\gamma_m`$ after the parameter $`s`$ has the length $`(1-s)\ell_m`$. So $`\gamma_m(s)`$ lies before the final piece of length $`\lambda_{m,k}`$, that is, $`G_{D_m}(x,\gamma_m(s))\ge2^{-k}`$. Since $`G_{D_m}\le G_B`$ and $`G_B(x,z)\to0`$ at $`\partial B`$, the limit $`\gamma(s)`$ lies in $`B`$. For each $`l`$ and all large $`m\ge l`$ we have $`g_l(\gamma_m(s))\ge2^{-k}`$ by (6). As $`g_l`$ is upper semicontinuous, $`g_l(\gamma(s))\ge2^{-k}`$. Now $`l\to\infty`$ and (5) give $`g_\infty(\gamma(s))\ge2^{-k}\gt0`$, and (4) gives $`\gamma(s)\notin b(E)`$. If $`\gamma(s)=x`$, then the claim holds because $`x\in V`$. $`\square`$

## 4. The limit path does not meet the polar set $`Z`$

**Lemma 4.** Almost surely $`\gamma(s)\notin Z`$ for all $`0\le s\le1`$.

*Proof.* Let $`B'`$ and $`B''`$ be the open balls with the centre of $`B`$ and the radii $`4R`$ and $`3R`$. Since $`Z\subset B`$ is polar, there is a positive superharmonic function $`p`$ in $`B'`$ with $`p=\infty`$ on $`Z`$. Let $`v=\log(1+p)`$. It is again positive and superharmonic, because $`\log(1+\cdot)`$ is increasing and concave.

*The gradient of $`v`$ is in $`L^2(B'')`$.* If $`p`$ is smooth and $`\varphi\in C_c^\infty(B')`$, then

```math
0\le\int\frac{\varphi^2(-\Delta p)}{1+p}=\int\nabla p\cdot\nabla\frac{\varphi^2}{1+p}=\int2\varphi\nabla\varphi\cdot\nabla v-\int\varphi^2|\nabla v|^2 .
```

So $`\int\varphi^2|\nabla v|^2\le4\int|\nabla\varphi|^2`$. For general $`p`$ we use the smooth means $`p^\varepsilon=p*\varphi_\varepsilon`$ with a radial kernel. They are superharmonic and increase to $`p`$ as $`\varepsilon\to0`$, and the bound carries over to the weak limit.

*An upper gradient.* Let $`f=|\nabla v|`$ in $`B''`$ and $`f=0`$ elsewhere. Let $`\rho=C\,\mathcal Mf`$, where $`\mathcal M`$ is the centred maximal function of Hardy and Littlewood. The function $`\rho`$ is lower semicontinuous and in $`L^2(\mathbb R^n)`$. The means $`v^\varepsilon=v*\varphi_\varepsilon`$ increase to $`v`$ at every point, and $`|\nabla v^\varepsilon|\le f*\varphi_\varepsilon\le\rho`$ in $`\overline B`$ for small $`\varepsilon`$, if the constant in $`\rho`$ is suitable. So for each path $`\alpha`$ of finite length in $`\overline B`$ from $`z`$ to $`z'`$ we have $`|v^\varepsilon(z)-v^\varepsilon(z')|\le\int_\alpha\rho\,ds`$. With $`\varepsilon\to0`$ we get

```math
v(z)\lt\infty,\ v(z')=\infty\quad\Longrightarrow\quad\int_\alpha\rho\,ds=\infty . \tag{8}
```

*Lower semicontinuity.* If paths $`\alpha_m`$ with a common Lipschitz constant converge uniformly to $`\alpha`$, and $`\sigma\ge0`$ is lower semicontinuous, then $`\int_\alpha\sigma\,ds\le\liminf\int_{\alpha_m}\sigma\,ds`$. For bounded and uniformly continuous $`\sigma`$ this follows from $`\sigma(\alpha_m)\to\sigma(\alpha)`$ uniformly and from the weak convergence $`\alpha_m'\to\alpha'`$. In general $`\sigma`$ is the limit of an increasing sequence of such functions.

*(a) The path $`\gamma`$ has almost surely length $`0`$ in $`P=\{z\in B'':v(z)=\infty\}`$.* The set $`P`$ is a Borel set of measure $`0`$. For an open set $`O\supset P\cap\overline B`$ the lower semicontinuity with $`\sigma=1_O`$ and Fatou's lemma give $`\mathbf E\,\ell(\gamma\cap O)\le\liminf\mathbf E\,\ell(\gamma_m\cap O)`$. By Lemma 2 this is as small as we like if $`|O|`$ is small.

*(b) Almost surely $`\int_{\gamma\setminus\overline B(x,r)}\rho\,ds\lt\infty`$ for all $`r\gt0`$.* It suffices to consider countably many $`r`$. Let $`t`$ be larger than the maximum of $`G_B(x,z)`$ over $`|z-x|\ge r`$. Outside $`\overline B(x,r)`$ we have $`G_{D_m}(x,\cdot)\lt t`$. The function $`\sigma=\rho\,1_{\{|z-x|\gt r\}}`$ is lower semicontinuous. By (1)

```math
\mathbf E\int_\gamma\sigma\,ds\le\liminf_{m\to\infty}\mathbf E\int_{\gamma_m\cap\{G_{D_m}(x,\cdot)\lt t\}}\rho\,ds\le t^{1/2}\Bigl(\int\rho^2dz\Bigr)^{1/2}\lt\infty .
```

*Conclusion.* We fix an outcome with (a) and (b). Suppose that $`\gamma(b)\in Z`$ for some $`b`$. As $`x\in V`$, we have $`\gamma(b)\ne x`$. Choose $`r`$ with $`0\lt r\lt|\gamma(b)-x|`$, and let $`a\lt b`$ be the last parameter before $`b`$ with $`|\gamma(a)-x|=r`$. The piece of $`\gamma`$ between $`a`$ and $`b`$ has positive length and lies outside $`\overline B(x,r)`$ except for its start. By (a) there is $`a'`$ with $`a\lt a'\lt b`$ and $`v(\gamma(a'))\lt\infty`$. As $`v(\gamma(b))=\infty`$, the integral of $`\rho`$ over the piece between $`a'`$ and $`b`$ is infinite by (8). This contradicts (b). $`\square`$

## 5. End of the proof

By Lemmas 3 and 4 we have almost surely, for $`0\le s\lt1`$,

```math
\gamma(s)\in B\setminus\bigl(b(E)\cup Z\bigr)=B\setminus E=V .
```

So $`\gamma`$ is almost surely a path of finite length from $`x`$ that stays in $`V`$ until its end. The end has the law $`\mu_x`$, so it is almost surely in $`b(E)\cap B`$ and not in $`V`$. Moreover $`\mathbf E\,\ell(\gamma)\le CR`$. This is the second statement of the theorem.

For the outer measure of the set $`N`$ of points that are not accessible, let $`\Omega_1\subset[0,1]`$ be a measurable set of full measure on which all this holds. By Lusin's theorem there are compact sets $`\Omega_j'\subset\Omega_1`$ with measures tending to $`1`$ on which $`\omega\mapsto\gamma(1)`$ is continuous. The images of these sets are compact, consist of accessible points, and have $`\mu_x`$-measures tending to $`1`$. So $`N`$ has outer measure $`0`$. $`\blacksquare`$

**Remark.** The set $`V`$ does not have to be a Borel set. The proof uses only that $`V`$ is the difference of the finely open Borel set $`B\setminus b(E)`$ and the polar set $`Z`$, and it works for every polar set $`Z`$ that does not contain $`x`$.

## References

* [AG] D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer, 2001.
* [BC] M. Brelot and G. Choquet, [Espaces et lignes de Green](https://doi.org/10.5802/aif.38), Ann. Inst. Fourier 3 (1951), 199–263.
* [BG] R. M. Blumenthal and R. K. Getoor, *Markov Processes and Potential Theory*, Academic Press, 1968.
* [D] J. L. Doob, *Classical Potential Theory and Its Probabilistic Counterpart*, Springer, 1984.
* [EFS] A. Eremenko, B. Fuglede and M. Sodin, [On the Riesz charge of the lower envelope of δ-subharmonic functions](https://doi.org/10.1007/BF01789240), Potential Analysis 1 (1992), 191–204.
