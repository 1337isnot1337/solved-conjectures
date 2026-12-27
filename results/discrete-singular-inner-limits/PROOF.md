# Discrete singular inner functions as uniform limits of continuous ones

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`\mathbb D`$ be the unit disc and $`\mathbb T`$ its boundary. Measures on $`\mathbb T`$ are finite and positive. For a singular measure $`\mu`$ on $`\mathbb T`$ let

```math
S_\mu(z)=\exp\int_{\mathbb T}\frac{z+t}{z-t}\,d\mu(t)\qquad(z\in\mathbb D)
```

be the corresponding singular inner function. It is called *discrete* if $`\mu`$ is a sum of point masses, and *continuous* if $`\mu`$ has no point masses. The norm $`\|\cdot\|_\infty`$ is the supremum over $`\mathbb D`$, and $`\|\mu\|=\mu(\mathbb T)`$.

K. Stephenson asked in [Problem 8.19 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=195) whether for each discrete $`S_\mu`$ there is some $`\delta\gt0`$ with $`\|S_\mu-S_\nu\|_\infty\gt\delta`$ for all continuous $`S_\nu`$. The answer depends on $`\mu`$, and in general it is no.

**Theorem 1.** Let $`\mu_0`$ be a discrete measure and $`\eta\gt0`$. There is a discrete measure $`\mu\ge\mu_0`$ with $`\|\mu-\mu_0\|\le\eta`$ such that $`S_\mu`$ is a uniform limit of continuous singular inner functions.

**Theorem 2.** Let $`\mu`$ be a singular measure with a point mass at some $`t\in\mathbb T`$, and suppose that $`t`$ is an isolated point of the closed support of $`\mu`$. Then $`\|S_\mu-S_\nu\|_\infty=2`$ for every continuous $`S_\nu`$.

For example, every $`\delta\lt2`$ works if $`\mu`$ is a finite sum of point masses and $`\mu\ne0`$. Theorem 1 shows that no $`\delta`$ works in general, and that this happens arbitrarily close to every discrete measure. The printed problem has the condition $`\mu\ge1`$. If it means that $`\|\mu\|\ge1`$, then one can start with $`\|\mu_0\|\ge1`$.

**Idea.** Section 2 gives two explicit Blaschke products $`J`$ and $`B`$ in the upper half-plane for which $`e^{i\zeta}J`$ and $`B`$ are close on the real line. We remove their zeros from the half-plane, and we also remove points that accumulate at the zeros of $`B`$. On the universal covering surface both functions become singular inner functions. The measure of the first one is discrete and that of the second one is continuous, because this depends on whether a puncture is isolated (Section 1). The first measure has nearly all of its mass in one point (Section 3). An infinite product gives Theorem 1 (Section 4).

**Conventions.** $`P_t(z)=(1-|z|^2)/|z-t|^2`$ is the Poisson kernel, and $`P[\lambda]=\int P_t\,d\lambda(t)`$. So $`-\log|S_\mu|=P[\mu]`$ and $`S_\mu(0)=e^{-\|\mu\|}`$. If $`f`$ is an inner function in $`\mathbb D`$ without zeros, then $`f=\gamma S_\mu`$ with $`|\gamma|=1`$ and $`P[\mu]=-\log|f|`$. $`\mathbb H`$ is the upper half-plane, and $`g(\zeta,b)=\log\bigl|\frac{\zeta-\bar b}{\zeta-b}\bigr|`$ is its Green's function.

## 1. Punctures and measures

**Lemma 1.** Let $`V\subset\mathbb D`$ be a domain and $`\ell\gt0`$ a harmonic function in $`V`$ that tends to $`0`$ at each point of $`\partial V\cap\mathbb D`$. Suppose that every harmonic function $`h`$ in $`V`$ with $`0\le h\le\ell`$ is a multiple of $`\ell`$. If $`\ell\le P[\lambda]`$ in $`V`$ for a measure $`\lambda`$, then there is $`t\in\mathbb T`$ with $`\ell\le\lambda(\{t\})P_t`$ in $`V`$.

*Proof.* Put $`\ell=0`$ in $`\mathbb D\setminus V`$. Then $`\ell`$ is continuous and subharmonic in $`\mathbb D`$. Let $`P[\lambda']`$ be its least harmonic majorant. Then $`\lambda'\le\lambda`$ and $`\lambda'\ne0`$. We show that $`\lambda'`$ is a point mass. If not, then $`\lambda'=\lambda_1+\lambda_2`$, where $`\lambda_1`$ and $`\lambda_2`$ are not zero and are carried by disjoint Borel sets. Let $`\ell_1`$ be the greatest harmonic minorant of $`\min(\ell,P[\lambda_1])`$ in $`V`$. Then $`\ell_2=\ell-\ell_1`$ is the least harmonic majorant of $`\max(0,\ell-P[\lambda_1])`$, which is at most $`P[\lambda_2]`$. So $`0\le\ell_i\le P[\lambda_i]`$ in $`V`$. By hypothesis $`\ell_i=c_i\ell`$ with $`c_1+c_2=1`$.

If $`c_1,c_2\gt0`$, then the subharmonic function $`\min(c_1,c_2)\,\ell`$ has the harmonic majorants $`P[\lambda_1]`$ and $`P[\lambda_2]`$. So its least harmonic majorant is $`P[\lambda'']`$ with $`\lambda''\le\lambda_1`$ and $`\lambda''\le\lambda_2`$. Hence $`\lambda''=0`$, a contradiction. If $`c_2=0`$, then $`\ell\le P[\lambda_1]`$. So $`\lambda'\le\lambda_1`$ and $`\lambda_2=0`$, a contradiction. The case $`c_1=0`$ is the same. $`\square`$

**The covering.** Let $`E\subset\mathbb H`$ be countable and closed in $`\mathbb H`$, and let $`\pi:\mathbb D\to\mathbb H\setminus E`$ be a universal covering map. The function $`\pi`$ has radial limits almost everywhere, in the closure of $`\mathbb H`$ on the sphere. A radial limit is never a point of $`\mathbb H\setminus E`$. Otherwise the end of the radius would lie in one sheet over a small disc, and the radius would converge to a point of $`\mathbb D`$. Each point of the countable set $`E\cup\{\infty\}`$ is a radial limit only on a set of measure zero. So the radial limits are real almost everywhere.

Therefore the positive harmonic functions $`\mathrm{Im}\,\pi`$ and $`g(\pi,b)`$ with $`b\in E`$ have radial limits $`0`$ almost everywhere. We write

```math
\mathrm{Im}\,\pi=P[\lambda_\infty],\qquad g(\pi,b)=P[\lambda_b] .
```

These measures are singular.

**Lemma 2.**

1. If $`b`$ is an isolated point of $`E`$, then $`\lambda_b`$ is discrete.
2. If $`b\in E`$ is a limit of other points of $`E`$, then $`\lambda_b`$ has no point masses.
3. If $`\lambda_\infty`$ has a point mass, then it is discrete.

The second statement goes back to [Stephenson (1978)](https://doi.org/10.1307/mmj/1029002008). [Mortini and Nicolau](https://mat.uab.cat/~artur/data/Frostmanshiftsofinnerfunctions2004.pdf#page=36) quote it for a compact set $`K\subset\mathbb D`$ of capacity zero. The covering map onto $`\mathbb D\setminus K`$ is a continuous singular inner function if $`0`$ is a limit point of $`K`$. We give a proof for our closed sets $`E`$.

*Proof of 3, and of 1 if $`\lambda_b`$ has a point mass.* Let $`v`$ be $`\mathrm{Im}\,\zeta`$ or $`g(\zeta,b)`$, with $`b`$ isolated in $`E`$. Let $`v\circ\pi=P[\lambda]`$, and let $`\lambda_d\ne0`$ be the discrete part of $`\lambda`$. If $`\gamma`$ is a deck transformation, then $`v\circ\pi\circ\gamma=v\circ\pi`$. Composition with $`\gamma`$ maps Poisson kernels to multiples of Poisson kernels, so it respects the splitting into a discrete and a continuous part. Hence $`P[\lambda_d]\circ\gamma=P[\lambda_d]`$, and $`P[\lambda_d]=\alpha\circ\pi`$ with a harmonic function $`\alpha`$ in $`\mathbb H\setminus E`$, $`0\le\alpha\le v`$.

Closed countable sets are removable for bounded harmonic functions. If $`v=\mathrm{Im}\,\zeta`$, then $`\alpha`$ extends to a positive harmonic function in $`\mathbb H`$ that is at most $`\mathrm{Im}\,\zeta`$, so it is a multiple of $`v`$. If $`v=g(\cdot,b)`$, then $`\alpha`$ extends to $`\mathbb H\setminus\{b\}`$. By Bôcher's theorem there is $`s\ge0`$ such that $`\alpha-s\,g(\cdot,b)`$ extends harmonically to $`\mathbb H`$. Away from $`b`$ its modulus is at most $`(1+s)g(\cdot,b)`$, which tends to $`0`$ at $`\mathbb R\cup\{\infty\}`$. So $`\alpha=s\,g(\cdot,b)`$.

In both cases $`\lambda_d=s\lambda`$ with $`s\gt0`$, so $`\lambda`$ is discrete.

*A point mass for 1.* Let $`b`$ be isolated in $`E`$. Take a closed disc $`|\zeta-b|\le r`$ in $`\mathbb H`$ that contains no other point of $`E`$, and let $`\Delta`$ be its interior. Let $`V`$ be a component of $`\pi^{-1}(\Delta\setminus\{b\})`$. A small circle around $`b`$ has winding number $`\pm1`$ about $`b`$, so no power of it is homotopic to a point in $`\mathbb H\setminus E`$. Hence $`\pi:V\to\Delta\setminus\{b\}`$ is a universal covering, and $`\log\frac{\pi-b}r`$ maps $`V`$ conformally onto the left half-plane. Let $`\ell=\log\frac r{|\pi-b|}`$ in $`V`$. It corresponds to $`-\mathrm{Re}\,s`$ in the left half-plane, where every positive harmonic function that is at most $`-\mathrm{Re}\,s`$ is a multiple of it. If $`z\in\partial V\cap\mathbb D`$, then $`|\pi(z)-b|=r`$, so $`\ell`$ tends to $`0`$ at $`z`$. By the maximum principle in $`\Delta`$ we have $`\log\frac r{|\zeta-b|}\le g(\zeta,b)`$. So $`\ell\le P[\lambda_b]`$ in $`V`$, and Lemma 1 gives a point mass of $`\lambda_b`$.

*Proof of 2.* Suppose that $`\lambda_b`$ has a point mass at $`t`$. Let $`h=\frac{\pi-b}{\pi-\bar b}`$, composed with a conformal map of $`\mathbb H`$ onto $`\mathbb D`$ that takes $`\infty`$ to $`t`$. So $`h`$ is a universal covering map from $`\mathbb H`$ onto $`X=\mathbb D\setminus E'`$, where $`0\in E'`$ and there are $`e_k\in E'\setminus\{0\}`$ with $`e_k\to0`$. We have

```math
-\log|h(x+iy)|=cy+\int_{\mathbb R}\frac{y\,d\rho(s)}{(x-s)^2+y^2},\qquad c\gt0,\quad\int\frac{d\rho(s)}{1+s^2}\lt\infty .
```

Hence $`h'/h=i\bigl(c+\int(s-z)^{-2}d\rho(s)\bigr)`$, and $`|h'(iy)/h(iy)|\to c`$ as $`y\to\infty`$ by dominated convergence.

Since $`h(iy)\to0`$, for all large $`k`$ there is $`y_k`$ with $`|h(iy_k)|=|e_k|`$, and $`y_k\to\infty`$. Let $`\rho_X`$ be the density of the hyperbolic metric of curvature $`-1`$ in $`X`$. A covering map is a local isometry, so $`\rho_X(h(z))|h'(z)|=1/\mathrm{Im}\,z`$. Since $`X\subset\mathbb C\setminus\{0,e_k\}`$, for $`|\omega|=|e_k|`$ we have

```math
|\omega|\,\rho_X(\omega)\ge|\omega|\,\rho_{\mathbb C\setminus\{0,e_k\}}(\omega)=\rho_{\mathbb C\setminus\{0,1\}}(\omega/e_k)\ge c_0:=\min_{|s|=1}\rho_{\mathbb C\setminus\{0,1\}}(s)\gt0 .
```

At $`s=1`$ the density is $`+\infty`$. So $`|h'(iy_k)/h(iy_k)|\le1/(c_0y_k)\to0`$, which contradicts the limit $`c`$. $`\square`$

## 2. Two Blaschke products

**Lemma 3.** Let $`c\gt0`$ and $`0\lt\eta\lt1`$. There are Blaschke products $`J`$ and $`B`$ in $`\mathbb H`$, meromorphic in $`\mathbb C`$, with the following properties.

1. $`|e^{i\zeta}J(\zeta)-B(\zeta)|\le\eta`$ for real $`\zeta`$.
2. $`J`$ and $`B`$ have no common zero.
3. Every zero $`\zeta\in\mathbb H`$ of $`J`$ or $`B`$ satisfies $`\mathrm{Im}\,\zeta\le\frac\eta2(1+|\zeta|)^{1/2}`$.
4. $`|J(i\beta)|\ge e^{-\eta}`$ for $`c\le\beta\le c+1`$.

*Proof.* We use the variable $`w=-i\zeta`$. So $`\mathbb H`$ becomes $`\{\mathrm{Re}\,w\gt0\}`$ and $`e^{i\zeta}=e^{-w}`$. Let $`0\lt\varepsilon\lt1`$, $`r\ge1`$, an integer $`n\ge8`$ and a real number $`N\ge2`$ be parameters. Put

```math
\kappa=\frac{1-\varepsilon}{1+w/r},\quad \beta_1=\kappa e^{-w},\quad \beta_2=\kappa\Bigl(1+\frac wn\Bigr)^{-n},\quad
P=e^{-Nw}\,\frac{w-r}{w+r}\Bigl(\frac{w-n}{w+n}\Bigr)^n .
```

For $`\mathrm{Re}\,w\ge0`$ we have $`|\beta_j|\le1-\varepsilon`$ and $`|P|\le e^{-N\mathrm{Re}\,w}`$, and $`|P|=1`$ on the imaginary axis. Let $`Q_j(w)=P(w)\,\overline{\beta_j(-\bar w)}`$. The poles cancel, and

```math
Q_1=-(1-\varepsilon)e^{-(N-1)w}\frac r{w+r}\Bigl(\frac{w-n}{w+n}\Bigr)^n,\qquad
Q_2=-(1-\varepsilon)e^{-Nw}\frac r{w+r}\Bigl(\frac{-n}{w+n}\Bigr)^n .
```

So $`Q_j`$ is analytic for $`\mathrm{Re}\,w\ge0`$, with $`|Q_j|\le(1-\varepsilon)e^{-(N-1)\mathrm{Re}\,w}`$. Let

```math
F_j=\frac{P+\beta_j}{1+Q_j},\qquad J=\frac{Pe^w+\kappa}{1+Q_1},\qquad B=F_2 .
```

Then $`F_1=e^{-w}J`$. All these functions are bounded and analytic for $`\mathrm{Re}\,w\gt0`$ and meromorphic in $`\mathbb C`$. On the imaginary axis $`Q_j=P\overline{\beta_j}`$ and $`|P+\beta_j|=|1+P\overline{\beta_j}|`$, so $`|F_j|=|J|=1`$ there. An inner function that is meromorphic in $`\mathbb C`$ is a Blaschke product times a factor $`e^{-aw}`$ with $`a\ge0`$. As $`w\to+\infty`$ on the real axis, $`|J|`$ and $`|B|`$ decrease only like the powers $`|\kappa|`$ and $`|\beta_2|`$. So $`a=0`$ for both, and $`J`$ and $`B`$ are Blaschke products.

*Property 1.* On the imaginary axis $`|1+P\overline{\beta_j}|\ge\varepsilon`$, and

```math
F_1-F_2=\frac{(\beta_1-\beta_2)-P^2(\overline{\beta_1}-\overline{\beta_2})+P(\beta_1\overline{\beta_2}-\overline{\beta_1}\beta_2)}{(1+P\overline{\beta_1})(1+P\overline{\beta_2})} .
```

The last bracket in the numerator has modulus at most $`2|\beta_1-\beta_2|`$. So $`|F_1-F_2|\le4\varepsilon^{-2}|\beta_1-\beta_2|`$. Let $`w=-ix`$ with real $`x`$. If $`|x|\le n/2`$, then $`\bigl|n\log(1+\frac wn)-w\bigr|\le x^2/n`$, and both $`w`$ and $`n\log(1+\frac wn)`$ have nonnegative real part. So $`|e^{-w}-(1+\frac wn)^{-n}|\le x^2/n`$. This also holds for $`|x|\gt n/2`$, because then $`x^2/n\ge2`$. As $`|\kappa|\le\min(1,r/|x|)`$, we get for $`x\ne0`$, and by continuity for $`x=0`$,

```math
|\beta_1-\beta_2|\le\frac r{|x|}\min\Bigl(2,\frac{x^2}n\Bigr)\le\frac{2r}{\sqrt n},\qquad |F_1-F_2|\le\frac{8r}{\varepsilon^2\sqrt n} .
\tag{1}
```

*Property 4.* For $`c\le\beta\le c+1`$ the value of $`J`$ at $`w=\beta`$ satisfies

```math
|J|\ge\frac{\kappa(\beta)-e^{-(N-1)\beta}}{1+e^{-(N-1)\beta}},\qquad \kappa(\beta)\ge\frac{1-\varepsilon}{1+(c+1)/r} .
```

*Property 3.* Let $`y=\mathrm{Re}\,w\gt0`$. At a zero of $`J`$ we have $`|P|=|\kappa|e^{-y}`$, and at a zero of $`B`$ we have $`|P|=|\beta_2|`$. Since $`|P|\le e^{-Ny}`$, in both cases

```math
(N-1)y\le\log\frac1{1-\varepsilon}+\log\Bigl(1+\frac{|w|}r\Bigr)+n\log\Bigl(1+\frac{|w|}n\Bigr)\le K(1+|w|)^{1/2}
```

with a number $`K`$ that depends only on $`\varepsilon,r,n`$.

*Choice of the parameters.* First choose $`\varepsilon`$ small and $`r`$ large, so that $`\kappa(\beta)\ge e^{-\eta/2}`$ for $`c\le\beta\le c+1`$. Then choose $`n`$ so large that the bound in (1) is at most $`\eta`$. All large $`N`$ now give the properties 1, 3 and 4.

*Property 2.* At a common zero $`P=-\beta_1=-\beta_2`$, hence $`e^w=(1+\frac wn)^n`$. This equation has countably many solutions, and it does not contain $`N`$. For each solution with $`\mathrm{Re}\,w\gt0`$ the equation $`|P(w)|=|\beta_1(w)|`$ holds for at most one $`N`$, because $`\beta_1(w)\ne0`$ and $`|P(w)|`$ is $`e^{-N\mathrm{Re}\,w}`$ times a number that does not depend on $`N`$. So all but countably many $`N`$ give property 2. $`\square`$

## 3. One point mass

**Proposition 4.** Let $`c\gt0`$, $`t\in\mathbb T`$ and $`\eta\gt0`$. There are a discrete measure $`\sigma`$ with $`\|\sigma\|\le\eta`$ and a measure $`\nu`$ without point masses such that $`\|S_{c\delta_t+\sigma}-S_\nu\|_\infty\le\eta`$.

*Proof.* Let $`0\lt\eta_1\lt1`$ be small. How small depends on $`c`$ and $`\eta`$ and is said below. Take $`J`$ and $`B`$ from Lemma 3 for $`c`$ and $`\eta_1`$. Around the zeros $`b`$ of $`B`$ in $`\mathbb H`$ take disjoint small closed discs that contain no zero of $`J`$, and in each of them a sequence of points different from $`b`$ that converges to $`b`$. Let $`E`$ consist of the zeros of $`J`$, the zeros of $`B`$ and these points. If the discs are small enough, then $`E`$ is closed in $`\mathbb H`$, its limit points in $`\mathbb H`$ are exactly the zeros of $`B`$, and

```math
\mathrm{Im}\,\zeta\le\eta_1(1+|\zeta|)^{1/2}\qquad(\zeta\in E) .
\tag{2}
```

If $`\eta_1`$ is small, then $`ic\notin E`$ by (2). Let $`\pi:\mathbb D\to\mathbb H\setminus E`$ be a universal covering map with $`\pi(0)=ic`$.

*A large simply connected part.* Let $`q(\zeta)=2\eta_1\mathrm{Re}\,(1-i\zeta)^{1/2}`$, with the principal branch. This is a positive harmonic function in $`\mathbb H`$. Since $`\mathrm{Re}(-i\zeta)\gt0`$, we have $`|\arg(1-i\zeta)|\lt\frac\pi2`$ and $`|1-i\zeta|\ge2^{-1/2}(1+|\zeta|)`$. So $`q(\zeta)\ge2^{1/4}\eta_1(1+|\zeta|)^{1/2}`$. Let $`\Omega=\{\zeta\in\mathbb H:\mathrm{Im}\,\zeta\gt q(\zeta)\}`$. By (2), $`\Omega\cap E=\varnothing`$. On vertical lines the derivative of $`\mathrm{Im}\,\zeta-q(\zeta)`$ is $`1-\eta_1\mathrm{Re}\,(1-i\zeta)^{-1/2}\ge1-\eta_1`$. So $`\Omega`$ is the region above the graph of a positive continuous function on $`\mathbb R`$, and it is simply connected. If $`\eta_1`$ is small, then $`i\beta\in\Omega`$ for all $`\beta\ge c`$.

Let $`V`$ be the component of $`\pi^{-1}(\Omega)`$ that contains $`0`$. Then $`\pi`$ maps $`V`$ conformally onto $`\Omega`$. Let $`\ell=\mathrm{Im}\,\pi-q(\pi)`$ in $`V`$. It is positive and harmonic, and it tends to $`0`$ at each point of $`\partial V\cap\mathbb D`$, since $`\pi`$ maps such a point into $`\partial\Omega`$. Let $`\Phi`$ be a conformal map of $`\Omega`$ onto $`\mathbb H`$ that fixes $`\infty`$. It extends to a homeomorphism of the closures, because $`\partial\Omega\cup\{\infty\}`$ is a Jordan curve. A positive harmonic function $`h\le\mathrm{Im}\,\zeta-q`$ in $`\Omega`$ vanishes on $`\partial\Omega`$. So $`h\circ\Phi^{-1}`$ is a positive harmonic function in $`\mathbb H`$ that vanishes on $`\mathbb R`$, and it is a multiple of $`\mathrm{Im}`$. The same is true for $`\mathrm{Im}\,\zeta-q`$ itself. So $`\ell`$ satisfies the hypothesis of Lemma 1. As $`\ell\le\mathrm{Im}\,\pi=P[\lambda_\infty]`$, there is $`t_0\in\mathbb T`$ with

```math
\ell\le\lambda_\infty(\{t_0\})P_{t_0}\le\mathrm{Im}\,\pi\qquad\text{in }V .
```

By Lemma 2, $`\lambda_\infty`$ is discrete.

*The base point.* For $`c\le\beta\le c+1`$ let $`z_\beta\in V`$ be the point with $`\pi(z_\beta)=i\beta`$, and let $`m(\beta)=\lambda_\infty(\{t_0\})P_{t_0}(z_\beta)`$. This is a continuous function with

```math
\beta-2\eta_1(1+\beta)^{1/2}\le m(\beta)\le\beta .
```

So $`m(c)\le c`$, and $`m(c+1)\ge c`$ if $`2\eta_1(c+2)^{1/2}\le1`$. Hence there is $`\beta`$ with $`m(\beta)=c`$ and $`0\le\beta-c\le2\eta_1(c+2)^{1/2}`$. We replace $`\pi`$ by $`\pi\circ A`$, where $`A`$ is the automorphism of $`\mathbb D`$ with $`A(0)=z_\beta`$ and $`A(t)=t_0`$. Then $`\pi(0)=i\beta`$ and $`\lambda_\infty(\{t\})=c`$.

*The two functions.* Let $`f=e^{i\pi}J(\pi)`$ and $`G=B(\pi)`$. They have no zeros in $`\mathbb D`$, because $`\pi`$ omits $`E`$. The radial limits of $`\pi`$ are real almost everywhere. So $`f`$ and $`G`$ are inner, and $`|f-G|\le\eta_1`$ almost everywhere on $`\mathbb T`$ and therefore in $`\mathbb D`$. Since $`J`$ and $`B`$ are Blaschke products,

```math
-\log|f|=\mathrm{Im}\,\pi+\sum_am_a\,g(\pi,a),\qquad -\log|G|=\sum_bm_b\,g(\pi,b),
```

where the sums are over the zeros of $`J`$ and of $`B`$ with their multiplicities. The zeros of $`J`$ are isolated points of $`E`$, and those of $`B`$ are limit points of $`E`$. By Lemma 2, $`f=\gamma_1S_{c\delta_t+\sigma}`$ with a discrete measure $`\sigma`$, and $`G=\gamma_2S_\nu`$ with a measure $`\nu`$ without point masses. Here $`|\gamma_1|=|\gamma_2|=1`$. Moreover

```math
c+\|\sigma\|=-\log|f(0)|=\beta-\log|J(i\beta)|\le\beta+\eta_1,\qquad \|\sigma\|\le2\eta_1(c+2)^{1/2}+\eta_1 .
```

*The constants.* Let $`\gamma=\gamma_2/\gamma_1`$, $`s=S_{c\delta_t+\sigma}(0)`$ and $`s'=S_\nu(0)`$. Then $`s,s'\gt0`$ and $`|s-\gamma s'|\le\eta_1`$. For small $`\eta_1`$ we have $`s\ge e^{-c-1}\gt\eta_1`$. Hence $`\mathrm{Re}\,\gamma\gt0`$. The distance of $`s`$ from the line $`\mathbb R\gamma`$ is $`s|\mathrm{Im}\,\gamma|`$, so $`|\gamma-1|\le\sqrt2\,|\mathrm{Im}\,\gamma|\le2\eta_1e^{c+1}`$. Therefore

```math
\|S_{c\delta_t+\sigma}-S_\nu\|_\infty\le\eta_1+2\eta_1e^{c+1} .
```

Both bounds are at most $`\eta`$ if $`\eta_1`$ is small. $`\square`$

## 4. Proof of Theorem 1

We use two simple facts. If $`\mu=\sum_i\mu_i`$ and $`\nu=\sum_i\nu_i`$ are finite singular measures, then $`S_\mu=\prod S_{\mu_i}`$, and

```math
\|S_\mu-S_\nu\|_\infty\le\sum_i\|S_{\mu_i}-S_{\nu_i}\|_\infty .
\tag{3}
```

If $`\|S_\mu-S_\nu\|_\infty\le\theta\le\frac12e^{-M}`$ and $`\|\mu\|\le M`$, then $`S_\nu(0)\ge e^{-\|\mu\|}-\theta`$ and

```math
\|\nu\|\le\|\mu\|+2\theta e^M .
\tag{4}
```

**Proposition 5.** Let $`\mu_0`$ be a discrete measure and $`\eta\gt0`$. There are a discrete measure $`\sigma`$ with $`\|\sigma\|\le\eta`$ and a measure $`\nu`$ without point masses such that $`\|S_{\mu_0+\sigma}-S_\nu\|_\infty\le\eta`$.

*Proof.* Let $`\mu_0=\sum_kc_k\delta_{t_k}`$ and $`M=\|\mu_0\|+1`$. We apply Proposition 4 to each $`c_k\delta_{t_k}`$ with a number $`\eta_k\le2^{-k}\min(\eta,\frac12e^{-M})`$, where $`k\ge1`$. This gives $`\sigma_k`$ and $`\nu_k`$. Put $`\sigma=\sum\sigma_k`$ and $`\nu=\sum\nu_k`$. By (4), $`\|\nu_k\|\le c_k+\eta_k+2\eta_ke^M`$, so $`\nu`$ is finite. A countable sum of measures without point masses has no point masses. The claim follows from (3). $`\square`$

**Construction.** We may assume that $`\eta\le1`$. Choose integers $`p(1),p(2),\dots`$ with $`0\le p(j)\lt j`$ such that every integer $`p\ge0`$ occurs infinitely often. Let $`\tau_0=\mu_0`$. If $`\tau_0,\dots,\tau_{j-1}`$ are defined, we apply Proposition 5 to the discrete measure $`\tau_{p(j)}+\cdots+\tau_{j-1}`$. We get a discrete measure $`\tau_j`$ with $`\|\tau_j\|\le2^{-j}\eta`$ and a measure $`\nu_j`$ without point masses such that

```math
\|S_{\tau_{p(j)}+\cdots+\tau_j}-S_{\nu_j}\|_\infty\le2^{-j} .
```

Let $`\mu=\sum_{j\ge0}\tau_j`$. This measure is discrete, $`\mu\ge\mu_0`$ and $`\|\mu-\mu_0\|\le\eta`$.

**Approximation.** Let $`k`$ be so large that $`2^{-k}\le\frac12e^{-\|\mu\|}`$. Choose $`j_1\ge k`$ with $`p(j_1)=0`$, then $`j_2\gt j_1`$ with $`p(j_2)=j_1+1`$, then $`j_3\gt j_2`$ with $`p(j_3)=j_2+1`$, and so on. The blocks

```math
\omega_1=\tau_0+\cdots+\tau_{j_1},\quad \omega_2=\tau_{j_1+1}+\cdots+\tau_{j_2},\quad\dots
```

have the sum $`\mu`$, and $`\|S_{\omega_i}-S_{\nu_{j_i}}\|_\infty\le2^{-j_i}`$. By (4), $`\|\nu_{j_i}\|\le\|\omega_i\|+2^{1-j_i}e^{\|\mu\|}`$. So $`\nu=\sum_i\nu_{j_i}`$ is a finite measure without point masses. By (3)

```math
\|S_\mu-S_\nu\|_\infty\le\sum_i2^{-j_i}\le2^{1-k} .
```

As $`k`$ can be arbitrarily large, Theorem 1 is proved. $`\square`$

## 5. Proof of Theorem 2

Let $`U`$ be an open arc around $`t`$ whose closure contains no other point of the support of $`\mu`$. Suppose that $`\nu`$ has no point masses and $`\|S_\mu-S_\nu\|_\infty\lt2`$.

Let $`s\in U\setminus\{t\}`$. Then $`S_\mu`$ is analytic at $`s`$, with $`|S_\mu(s)|=1`$. Let $`\gamma=S_\mu(s)`$. Near $`s`$ the boundary values of $`S_\nu`$ have modulus 1 and a distance from $`\gamma`$ that is bounded away from $`2`$. So there are $`d\gt0`$ and an arc $`U_s`$ around $`s`$ with $`\mathrm{Re}(\bar\gamma S_\nu)\ge-1+d`$ almost everywhere on $`U_s`$. Since $`\mathrm{Re}(\bar\gamma S_\nu)\ge-1`$ everywhere, the Poisson integral gives $`\mathrm{Re}(\bar\gamma S_\nu)\ge-1+\frac d2`$ in $`\mathbb D`$ near $`s`$. There the function $`k=(\gamma-S_\nu)/(\gamma+S_\nu)`$ is bounded, and $`\mathrm{Re}\,k`$ has the boundary values $`0`$ almost everywhere. So $`\mathrm{Re}\,k`$ is continuous with the value $`0`$ on an arc around $`s`$. By the reflection principle $`k`$ and $`S_\nu`$ are analytic at $`s`$, and $`|S_\nu|=1`$ on an arc around $`s`$. Hence $`\nu`$ has no mass near $`s`$.

So $`U\setminus\{t\}`$ does not meet the support of $`\nu`$. As $`\nu(\{t\})=0`$, we get $`\nu(U)=0`$, and $`S_\nu`$ is analytic at $`t`$. On the other hand $`S_\mu=S_{c\delta_t}S_{\mu-c\delta_t}`$ with $`c=\mu(\{t\})\gt0`$. The second factor is analytic at $`t`$, and the argument of the first one is unbounded on $`U\setminus\{t\}`$ near $`t`$. So $`S_\mu\overline{S_\nu}`$ takes the value $`-1`$ on $`U\setminus\{t\}`$ at a point where both functions are analytic. Hence $`\|S_\mu-S_\nu\|_\infty=2`$, a contradiction. $`\square`$
