# The lower radial growth of Hadamard gap series

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

Let

```math
f(z)=\sum_{k\ge0}a_kz^{n_k}\quad(|z|\lt1),\qquad n_0\ge1,\quad n_{k+1}\ge q\,n_k,\quad q\gt1,\qquad m_0(r)=\max_k|a_k|r^{n_k}.
```

**Theorem.** If $`m_0(r)\to\infty`$ as $`r\to1^-`$, then

```math
\liminf_{r\to1^-}\frac{|f(re^{i\theta})|}{m_0(r)}=0\qquad\text{for almost every }\theta .
```

This answers [Problem 5.67 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=110), posed by Gnuschke and Pommerenke. The set $`E`$ of that problem, where the lower limit is positive, always has measure 0.

The proof has two parts. Section 2 shows that the lower limit is finite almost everywhere. Section 3 shows that it cannot be finite and positive on a set of positive measure.

## 1. Notation and lacunary sums

$`C`$ denotes constants that depend only on $`q`$ and may change from line to line. We drop the terms with $`a_k=0`$. For $`x\gt0`$ put

```math
f(x,\theta)=\sum_ka_ke^{-n_kx}e^{in_k\theta},\qquad c_k(x)=|a_k|e^{-n_kx},\qquad \mu(x)=\max_kc_k(x)=m_0(e^{-x}),
```

and let $`\nu(x)`$ be the largest $`k`$ with $`c_k(x)=\mu(x)`$. The series converge absolutely and locally uniformly for $`x\gt0`$. The function $`\log\mu`$ is convex and strictly decreasing, and $`\mu(x)\to\infty`$ as $`x\to0`$. If $`0\lt y\lt x`$, then

```math
\mu(y)\ge c_{\nu(x)}(y)=\mu(x)e^{n_{\nu(x)}(x-y)},\qquad \nu(y)\ge\nu(x). \tag{1}
```

The second statement holds because $`c_k(y)/c_j(y)=e^{-(n_j-n_k)(x-y)}c_k(x)/c_j(x)`$, which is less than 1 for $`k\lt j=\nu(x)`$. Put

```math
Z(x,\theta)=\frac{|f(x,\theta)|}{\mu(x)},\qquad \ell(\theta)=\liminf_{x\to0}Z(x,\theta)\in[0,\infty].
```

The theorem says that $`\ell=0`$ almost everywhere. The function $`\ell`$ is measurable because $`Z`$ is continuous.

Since the $`n_k`$ grow geometrically, for all $`t,N\gt0`$

```math
\sum_{n_kt\ge1}e^{-n_kt}\le\sigma:=\sum_{i\ge0}e^{-q^i},\qquad \sum_kn_kt\,e^{-n_kt}\le C,\qquad \sum_{n_k\le N}n_k\le\frac{q}{q-1}N . \tag{2}
```

**Lemma 1.** Let $`I`$ be an interval, $`K`$ a set of indices with least element $`k_0`$, and $`\delta=1/(|I|n_{k_0})\le2`$. Let $`0\le m\le n_{k_0}/q`$ and

```math
H(\theta)=\sum_{k\in K}h_ke^{i(n_k-m)\theta},\qquad |h_k|\le2,\quad \sum_K|h_k|\lt\infty,\quad T=\sum_K|h_k|^2 .
```

Let $`\mathbb E`$ be the mean value over $`I`$. Then

```math
|\mathbb EH|\le C\delta,\qquad |\mathbb EH^2|\le C\delta,\qquad \bigl|\mathbb E|H|^2-T\bigr|\le C\delta,\qquad \mathbb E|H|^4\le C(T^2+\delta).
```

*Proof.* For real $`\omega\ne0`$ we have $`|\mathbb Ee^{i\omega\theta}|\le2/(|\omega||I|)`$. The numbers $`n_k-m`$, the sums $`(n_k-m)+(n_j-m)`$ and, for $`j\ne k`$, the differences $`n_k-n_j`$ have modulus at least $`(1-1/q)n_{\max(j,k)}`$. There are at most $`2(k-k_0)+1`$ pairs in $`K`$ with maximum $`k`$, and $`1/(n_k|I|)\le\delta q^{-(k-k_0)}`$. Hence each of the first three quantities is at most $`C\delta\sum_{i\ge0}(2i+1)q^{-i}\le C\delta`$.

For the last bound let $`p`$ be the least integer with $`q^p\ge4`$ and split $`K`$ into $`p`$ residue classes modulo $`p`$. It is enough to treat one class, in which $`n_k\ge4n_j`$ for $`k\gt j`$. Expand $`\mathbb E|H|^4`$ into terms $`h_ah_b\bar h_c\bar h_d\,\mathbb Ee^{i(n_a+n_b-n_c-n_d)\theta}`$.

* The terms with $`\{a,b\}=\{c,d\}`$ contribute at most $`2T^2`$.
* If the pairs share exactly one index, that index cancels in the exponent. These terms contribute at most $`4T\sum_{j\ne k}|h_jh_k||\mathbb Ee^{i(n_j-n_k)\theta}|\le CT\delta`$.
* If the pairs are disjoint, let $`g`$ be the largest of the four indices. The two indices in the other pair are smaller, so the exponent has modulus at least $`n_g-2n_g/4=n_g/2`$. At most $`4(g-k_0+1)^3`$ quadruples have maximum $`g`$, so these terms contribute at most $`C\delta`$.

Finally $`T\delta\le T^2+\delta^2\le T^2+2\delta`$. ∎

## 2. The lower limit is finite almost everywhere

### Intervals adapted to a level

Let $`\sigma_1=2\sigma`$. For $`x\gt0`$ let

```math
\kappa(x)=\min\Bigl\{k\ge\nu(x):\ \sum_{i\gt k}c_i(x)\le\sigma_1\mu(x)\Bigr\},\qquad N(x)=n_{\kappa(x)}.
```

If $`y\lt x`$, then $`\kappa(y)\ge\kappa(x)`$. Indeed, let $`k=\kappa(y)`$. Then $`k\ge\nu(y)\ge\nu(x)`$, and for $`i\gt k`$

```math
\frac{c_i(x)}{\mu(x)}\le\frac{c_i(x)}{c_{\nu(y)}(x)}\le\frac{c_i(y)}{c_{\nu(y)}(y)}=\frac{c_i(y)}{\mu(y)},
```

so $`\sum_{i\gt k}c_i(x)\le\sigma_1\mu(x)`$ and $`\kappa(x)\le k`$.

Call $`(x,J)`$ *admissible* if $`J`$ is an interval of the circle with $`\frac1{2N(x)}\lt|J|\le\frac1{N(x)}`$. Let $`\theta_J`$ be the midpoint of $`J`$. For $`\theta,\theta'\in J`$, by (2),

```math
|f(x,\theta)-f(x,\theta')|\le\sum_{i\le\kappa(x)}c_i(x)n_i|J|+2\sum_{i\gt\kappa(x)}c_i(x)\le C_2\mu(x). \tag{3}
```

### One step

Let $`s_0\ge8`$ be a large constant that depends only on $`q`$, with $`s_0^{3/2}\gt\sigma_1`$. Let $`(x,J)`$ be admissible with

```math
s:=Z(x,\theta_J)\ge s_0 .
```

Put $`T=s^{3/2}`$ and let $`x'`$ be the largest $`y\lt x`$ such that

```math
\text{(a)}\ \ \mu(y)\ge2\mu(x)\qquad\text{or}\qquad\text{(b)}\ \ \sum_{i\gt\kappa(x)}c_i(y)^2\ge T\mu(x)^2 .
```

Both left sides are continuous and increase as $`y`$ decreases, and $`\mu(y)\to\infty`$. At $`y=x`$ neither inequality holds, since $`\sum_{i\gt\kappa(x)}c_i(x)^2\le\mu(x)\sum_{i\gt\kappa(x)}c_i(x)\le\sigma_1\mu(x)^2`$. So $`x'`$ exists, $`\mu(x')\le2\mu(x)`$, $`\sum_{i\gt\kappa(x)}c_i(x')^2\le T\mu(x)^2`$, and equality holds in at least one of these two relations.

Let $`d=x-x'`$. We claim that

```math
N(x)\,d\le1. \tag{4}
```

By (1), $`e^{n_{\nu(x)}d}\le2`$, so $`n_{\nu(x)}d\lt1`$. Let $`k`$ be the largest index with $`n_kd\le1`$. Then $`k\ge\nu(x)`$. For $`i\gt k`$ we have $`c_i(x)=c_i(x')e^{-n_id}\le2\mu(x)e^{-n_id}`$, and (2) gives $`\sum_{i\gt k}c_i(x)\le2\sigma\mu(x)=\sigma_1\mu(x)`$. Hence $`\kappa(x)\le k`$, which is (4).

For $`\theta\in J`$ write $`f(x',\theta)=f(x,\theta_J)+H(\theta)+e(\theta)`$ with

```math
H(\theta)=\sum_{i\gt\kappa(x)}a_ie^{-n_ix'}e^{in_i\theta} .
```

Then $`e(\theta)`$ is the sum of $`a_ie^{-n_ix'}\bigl(e^{in_i\theta}-e^{-n_id}e^{in_i\theta_J}\bigr)`$ over $`i\le\kappa(x)`$, minus the sum of $`a_ie^{-n_ix}e^{in_i\theta_J}`$ over $`i\gt\kappa(x)`$. By (2) and (4),

```math
|e(\theta)|\le\sum_{i\le\kappa(x)}2\mu(x)\,n_i(d+|J|)+\sigma_1\mu(x)\le C\mu(x).
```

The coefficients of $`H/\mu(x)`$ have modulus at most 2, and $`n_i|J|\ge qN(x)|J|\gt\frac12`$ for $`i\gt\kappa(x)`$. So Lemma 1 applies to $`H/\mu(x)`$ on $`J`$ with $`m=0`$. Put

```math
z=\frac{f(x,\theta_J)}{\mu(x)},\qquad w=\frac{H+e}{\mu(x)},\qquad T'=\mu(x)^{-2}\sum_{i\gt\kappa(x)}c_i(x')^2\le T .
```

Then $`|z|=s`$, $`f(x',\theta)=\mu(x)(z+w(\theta))`$, and with $`\mathbb E`$ the mean over $`J`$, since $`T\ge1`$,

```math
|\mathbb Ew|\le C,\qquad |\mathbb Ew^2|\le C\sqrt T,\qquad \mathbb E|w|^2\ge T'-C\sqrt T,\qquad \mathbb E|w|^4\le CT^2 . \tag{5}
```

### A concave function of the logarithm

For $`t\ge0`$ let $`U(t)=\sqrt{1+\log^+t}`$.

**Lemma 2.** Let $`|z|\ge2`$, $`w\in\mathbb C`$, $`\zeta=w/z`$ and $`L=1+\log|z|`$. Then

```math
U(|z+w|)\le U(|z|)+\frac1{2\sqrt L}\mathop{\mathrm{Re}}\Bigl(\zeta-\frac{\zeta^2}2\Bigr)-\frac1{8L^{3/2}}(\mathop{\mathrm{Re}}\zeta)^2+C|\zeta|^3 .
```

*Proof.* Let $`|\zeta|\le\frac12`$. Then $`|z+w|\ge1`$ and $`U(|z+w|)=\sqrt{L+\rho}`$ with $`\rho=\mathop{\mathrm{Re}}\log(1+\zeta)`$. Here $`|\rho-\mathop{\mathrm{Re}}(\zeta-\zeta^2/2)|\le|\zeta|^3`$, and $`\rho^2\ge(\mathop{\mathrm{Re}}\zeta)^2-C|\zeta|^3`$. The lemma follows from $`\sqrt{L+\rho}\le\sqrt L+\frac{\rho}{2\sqrt L}-\frac{\rho^2}{8L^{3/2}}+C|\rho|^3`$ and $`L\ge1`$. If $`|\zeta|\gt\frac12`$, then $`\log^+|z+w|\le\log|z|+|\zeta|`$, so $`U(|z+w|)\le U(|z|)+\frac12|\zeta|`$. All terms that involve $`\zeta`$ are now at most $`C|\zeta|^3`$ in modulus. ∎

Take the mean over $`J`$. Since $`\mathbb E(\mathop{\mathrm{Re}}\zeta)^2=\frac12\mathbb E|\zeta|^2+\frac12\mathop{\mathrm{Re}}\mathbb E\zeta^2`$, (5) gives with $`L=1+\log s`$

```math
\mathbb EU(|z+w|)\le U(s)+C\Bigl(\frac1s+\frac{\sqrt T}{s^2}+\frac{T^{3/2}}{s^3}\Bigr)-\frac{T'}{16L^{3/2}s^2}\le U(s)+Cs^{-3/4}-\frac{T'}{16L^{3/2}s^2}. \tag{6}
```

By (5) also $`\mathbb P(|w|\gt s/2)\le CT^2s^{-4}=C/s`$, where $`\mathbb P`$ is the normalized measure on $`J`$.

* If equality holds in (b), then $`T'=T`$. As $`\mu(x')\ge\mu(x)`$, we have $`Z(x',\theta)\le|z+w|`$, so $`\mathbb EU(Z(x',\cdot))\le U(s)+Cs^{-3/4}-\frac1{16}L^{-3/2}s^{-1/2}`$.
* If equality holds in (a), then $`Z(x',\theta)=|z+w|/2`$. Where $`|w|\le s/2`$ we have $`2\le|z+w|\le3s/2`$, hence

  $`\displaystyle U(|z+w|/2)\le U(|z+w|)-\frac{\log2}{2U(|z+w|)}\le U(|z+w|)-\frac{\log2}{2\sqrt{2L}}.`$

  This happens with probability at least $`\frac12`$ if $`s_0`$ is large. So $`\mathbb EU(Z(x',\cdot))\le U(s)+Cs^{-3/4}-\frac1{10}L^{-1/2}`$.

Now $`N(x')\ge N(x)`$. Let $`p`$ be the least positive integer with $`|J|/p\le1/N(x')`$, and divide $`J`$ into $`p`$ half-open intervals $`J'`$ of equal length. Then $`|J|/p\gt\frac1{2N(x')}`$. This is clear for $`p=1`$, and for $`p\ge2`$ it follows from $`|J|/(p-1)\gt1/N(x')`$. So every $`(x',J')`$ is admissible. By (3), $`Z(x',\theta_{J'})\le Z(x',\theta)+C_2`$ for $`\theta\in J'`$. If $`Z(x',\theta)\ge s/8`$, this changes $`U`$ by at most $`C/s`$. Since $`Z(x',\theta)\ge|z+w|/2`$, the opposite case requires $`|w|\gt s/2`$. It has probability at most $`C/s`$, and there $`U`$ changes by at most $`C`$. Altogether

```math
\frac1p\sum_{J'}U(Z(x',\theta_{J'}))\le U(s)+Cs^{-3/4}-\min\Bigl(\frac{1}{16L^{3/2}s^{1/2}},\frac1{10L^{1/2}}\Bigr)\le U(Z(x,\theta_J)), \tag{7}
```

if $`s_0`$ is chosen large enough in terms of $`q`$.

### The supermartingale

Fix $`x_0\gt0`$. Divide the circle into equal half-open intervals $`J`$, as few as possible with $`|J|\le1/N(x_0)`$. There are at least two, so as above every $`(x_0,J)`$ is admissible. From a partition into intervals $`J`$ with levels $`x_J`$ we get the next one as follows. If $`Z(x_J,\theta_J)\lt s_0`$, keep $`J`$ and $`x_J`$ forever. Otherwise replace $`J`$ by the intervals $`J'`$ with the level $`x'`$ of the step above. After $`t`$ steps let $`J_t(\theta)`$ be the interval that contains $`\theta`$, let $`x_t(\theta)`$ be its level, and let

```math
Y_t(\theta)=U\bigl(Z(x_t(\theta),\theta_{J_t(\theta)})\bigr).
```

By (7), $`Y_t`$ is a nonnegative supermartingale for the normalized measure on the circle and the increasing sequence of finite partitions. So for almost every $`\theta`$ it converges to a finite limit.

If $`\theta`$ is never in an interval that is kept, then $`x_t(\theta)\to0`$. Suppose instead that $`x_t=x_t(\theta)`$ decreases to $`x_\infty\gt0`$. The integers $`\kappa(x_t)`$ increase and are at most $`\kappa(x_\infty)`$, so they are eventually equal to some $`k`$. By continuity $`\sum_{i\gt k}c_i(x_\infty)\le\sigma_1\mu(x_\infty)`$. Case (a) occurs only finitely often because $`\mu(x_t)\le\mu(x_\infty)`$. Therefore $`\sum_{i\gt k}c_i(x_{t+1})^2\ge s_0^{3/2}\mu(x_t)^2`$ for all large $`t`$, and in the limit

```math
s_0^{3/2}\mu(x_\infty)^2\le\sum_{i\gt k}c_i(x_\infty)^2\le\mu(x_\infty)\sum_{i\gt k}c_i(x_\infty)\le\sigma_1\mu(x_\infty)^2 .
```

This contradicts $`s_0^{3/2}\gt\sigma_1`$.

Apply this construction with $`x_0=1/j`$ for $`j=1,2,\dots`$. For almost every $`\theta`$ one of two things happens. For some $`j`$ the point is never in an interval that is kept. Then $`Y_t(\theta)`$ is bounded, $`x_t(\theta)\to0`$, and (3) shows that $`Z(x_t(\theta),\theta)`$ is bounded. Or for every $`j`$ the point is in an interval that is kept, and (3) gives some $`x\le1/j`$ with $`Z(x,\theta)\le s_0+C_2`$. In both cases $`\ell(\theta)\lt\infty`$. So

```math
\ell(\theta)\lt\infty\qquad\text{for almost every }\theta. \tag{8}
```

## 3. The lower limit is not finite and positive

Suppose that $`\{0\lt\ell\lt\infty\}`$ has positive measure. Then there is $`\ell_0\in(0,\infty)`$ such that $`\{|\ell-\ell_0|\lt\eta\}`$ has positive measure for every $`\eta\gt0`$. Let $`m\ge3`$ be an integer. For every $`\theta`$ in $`\{|\ell-\ell_0|\lt\ell_0/m\}`$ we have $`Z(x,\theta)\ge(1-\frac2m)\ell_0`$ for all small $`x`$. So there are $`\tau_m\gt0`$ and a set $`G_m`$ of positive measure such that

```math
|\ell(\theta)-\ell_0|\lt\frac{\ell_0}m\quad\text{and}\quad Z(x,\theta)\ge\Bigl(1-\frac2m\Bigr)\ell_0\ \ (0\lt x\lt\tau_m)\qquad\text{for }\theta\in G_m . \tag{9}
```

Let $`\theta_m\in G_m`$ be a density point of $`G_m`$. There are arbitrarily small $`x`$ with $`Z(x,\theta_m)\le(1+\frac2m)\ell_0`$. Choose such an $`x_m`$ so small that $`(m+1)x_m\lt\tau_m`$ and

```math
|I\setminus G_m|\le m^{-2}|I|\quad\text{for every interval }I\text{ with centre }\theta_m\text{ and }|I|\le2mx_m . \tag{10}
```

### Rescaling

Let $`h_m\in(0,x_m)`$ be defined by $`\mu(x_m-h_m)=2\mu(x_m)`$. For $`w=u+iy`$ with $`y\gt-x_m/h_m`$ put

```math
F_m(w)=\frac{f(x_m+h_my,\ \theta_m+h_mu)}{\mu(x_m)}=\sum_kb_ke^{i\lambda_kw},\qquad \lambda_k=n_kh_m,\quad b_k=\frac{a_ke^{-n_kx_m}e^{in_k\theta_m}}{\mu(x_m)},
```

where the dependence of $`\lambda_k`$ and $`b_k`$ on $`m`$ is suppressed. This is analytic in $`w`$. Let

```math
M_m(y)=\frac{\mu(x_m+h_my)}{\mu(x_m)}=\max_k|b_k|e^{-\lambda_ky} .
```

Then $`M_m(0)=1`$ and $`M_m(-1)=2`$, so

```math
|b_k|\le1,\qquad |b_k|\le2e^{-\lambda_k}. \tag{11}
```

By (2), $`|F_m'(u+iy)|\le\sum_k2\lambda_ke^{-\lambda_k(1+y)}\le C/(1+y)`$ for $`y\gt-1`$. By (9) and the choice of $`x_m`$, $`|F_m(0)|=Z(x_m,\theta_m)\to\ell_0`$. The function $`\log M_m`$ is convex and decreasing, and its values at $`-1`$ and $`0`$ are $`\log2`$ and $`0`$, so $`\log M_m(y)\ge-y\log2`$ for $`y\ge0`$. Hence after passing to a subsequence

* $`F_m\to F`$ locally uniformly in the half-plane $`\Pi=\{\mathop{\mathrm{Im}}w\gt-1\}`$, with $`F`$ analytic and $`|F(0)|=\ell_0`$,
* $`M_m\to M`$ locally uniformly on $`(-1,\infty)`$, with $`M\gt0`$, $`\log M`$ convex and nonincreasing, $`M(0)=1`$.

Let $`w=u+iy\in\Pi`$ be fixed and let $`m`$ be large. By (10) with $`|I|=2mh_m`$, the set of $`u'\in[-m,m]`$ with $`\theta_m+h_mu'\notin G_m`$ has measure at most $`2/m`$. So there is $`u'`$ with $`|u'-u|\le3/m`$ and $`\theta_m+h_mu'\in G_m`$. Since $`x_m+h_my\le(m+1)x_m\lt\tau_m`$, (9) gives $`|F_m(u'+iy)|\ge(1-\frac2m)\ell_0M_m(y)`$. In the limit

```math
|F(u+iy)|\ge\ell_0M(y)\qquad(u+iy\in\Pi).
```

So $`F`$ has no zeros in $`\Pi`$. The function $`\log|F(u+iy)|-\log M(y)-\log\ell_0`$ is superharmonic in $`\Pi`$, because $`\log M`$ is convex. It is nonnegative and vanishes at $`w=0`$. By the minimum principle it is identically 0. Then $`\log M(y)`$ is harmonic, hence affine in $`y`$, and there are $`\lambda\ge0`$ and $`\alpha\in\mathbb R`$ with

```math
M(y)=e^{-\lambda y},\qquad F(w)=\ell_0e^{i\alpha}e^{i\lambda w}. \tag{12}
```

### The coefficients

Let $`0\lt\eta\lt1`$. Let $`\chi`$ be a Schwartz function whose transform $`\hat\chi(\xi)=\int\chi(u)e^{i\xi u}\,du`$ is supported in $`[-\eta,\eta]`$, with $`\hat\chi(0)=1`$. The derivatives $`F_m'`$ are bounded on $`\mathbb R`$ by $`C`$ and converge locally uniformly to $`F'`$. So, uniformly in $`\tau\in\mathbb R`$,

```math
\sum_ki\lambda_kb_k\hat\chi(\lambda_k-\tau)=\int F_m'(u)e^{-i\tau u}\chi(u)\,du\ \longrightarrow\ i\lambda\ell_0e^{i\alpha}\hat\chi(\lambda-\tau)\qquad(m\to\infty). \tag{13}
```

(i) *For every $`\delta\in(0,1)`$, the maximum of $`|b_k|`$ over all $`k`$ with $`\lambda_k\ge\delta`$ and $`|\lambda_k-\lambda|\ge\delta`$ tends to 0.* Take $`\eta\lt(1-1/q)\delta`$ and $`\tau=\lambda_k`$. For $`j\ne k`$ we have $`|\lambda_j-\lambda_k|\ge(1-1/q)\lambda_k\gt\eta`$, so the left side of (13) is $`i\lambda_kb_k`$, and the right side is 0.

(ii) *If $`\lambda\gt0`$, then $`\ell_0=1`$, and $`\nu=\nu(x_m)`$ satisfies $`|b_\nu|=1`$, $`\lambda_\nu\to\lambda`$ and $`b_\nu\to e^{i\alpha}`$.* By definition $`|b_\nu|=1`$. If $`\lambda_\nu`$ does not tend to $`\lambda`$, then by (i) it tends to 0 along a subsequence, and $`M(1)\ge\lim e^{-\lambda_\nu}=1\gt e^{-\lambda}`$, a contradiction. So $`\lambda_\nu\to\lambda`$. For small $`\eta`$ and large $`m`$, $`\nu`$ is the only index $`k`$ with $`|\lambda_k-\lambda|\le\eta`$, and (13) with $`\tau=\lambda`$ gives $`b_\nu\to\ell_0e^{i\alpha}`$. Hence $`\ell_0=1`$.

For fixed $`0\lt\delta\lt\Lambda`$ the number of indices with $`\delta\le\lambda_k\le\Lambda`$ is bounded. So by (i) there are $`\delta_m\to0`$ and $`\Lambda_m\to\infty`$ such that

```math
\sum_{k\in K_m}|b_k|e^{\lambda_k}\to0, \tag{14}
```

where $`K_m`$ is the set of all $`k`$ with $`\delta_m\le\lambda_k\le\Lambda_m`$, without $`k=\nu(x_m)`$ if $`\lambda\gt0`$. By (11),

```math
\sum_{\lambda_k\gt\Lambda_m}|b_k|e^{\lambda_k/2}\le\sum_{\lambda_k\gt\Lambda_m}2e^{-\lambda_k/2}\to0. \tag{15}
```

Let $`\varepsilon\in(0,1)`$ be fixed with $`\varepsilon\ell_0\le1`$. It will be chosen small in terms of $`q`$. We now go down to the level at which the terms with larger frequencies first have relative size $`\varepsilon`$. In both cases we find intervals $`I_m`$ with centre $`\theta_m`$ and functions $`g_m,e_m`$ on $`I_m`$ such that

```math
|1+g_m+e_m|\ge1-\frac2m\ \text{ on }I_m\cap G_m,\qquad \sup_{I_m}|e_m|\to0,\qquad \frac{|I_m\setminus G_m|}{|I_m|}\to0, \tag{16}
```

and, with $`\mathbb E`$ the mean over $`I_m`$,

```math
\mathbb Eg_m\to0,\qquad \mathbb Eg_m^2\to0,\qquad \mathbb E|g_m|^2\to\varepsilon^2,\qquad \limsup\mathbb E|g_m|^4\le C\varepsilon^4 . \tag{17}
```

### Case $`\lambda=0`$

Let $`A(y)^2=\sum_{\lambda_k\gt\Lambda_m}|b_k|^2e^{-2\lambda_ky}`$ for $`-1\le y\le0`$. By (15), $`A(-\frac12)\to0`$. Some $`k`$ has $`|b_k|e^{\lambda_k}=M_m(-1)=2`$. For large $`m`$ it satisfies $`\lambda_k\gt\Lambda_m`$, because $`|b_k|e^{\lambda_k}\le e^{\delta_m}\lt2`$ if $`\lambda_k\lt\delta_m`$, and (14) excludes the indices between. So $`A(-1)\ge2`$, and there is $`y_m\in(-1,-\frac12)`$ with $`A(y_m)=\varepsilon\ell_0`$. Put

```math
H_m(u)=\sum_{\lambda_k\gt\Lambda_m}b_ke^{i\lambda_k(u+iy_m)},\qquad g_m=\frac{e^{-i\alpha}H_m}{\ell_0},\qquad |u|\le1,\quad \theta=\theta_m+h_mu .
```

By (14), uniformly for $`|u|\le1`$,

```math
F_m(u+iy_m)-H_m(u)=\sum_{\lambda_k\lt\delta_m}b_ke^{i\lambda_k(u+iy_m)}+o(1)=\sum_{\lambda_k\lt\delta_m}b_k+o(1)=F_m(0)+o(1)=\ell_0e^{i\alpha}+o(1).
```

The second equality holds because $`|e^{i\lambda_kw}-1|\le C\lambda_k`$ for $`|w|\le2`$ and $`\lambda_k\le1`$, and $`\sum_{\lambda_k\lt\delta_m}\lambda_k\le C\delta_m`$. The third uses (14) and (15). Let $`I_m`$ be the interval $`|\theta-\theta_m|\le h_m`$ and $`1+g_m+e_m=e^{-i\alpha}F_m(u+iy_m)/\ell_0`$. Then (16) follows from (9), (10) and $`M_m(y_m)\ge1`$. Lemma 1 applies to $`H_m`$ with $`m=0`$ there, since its coefficients have modulus at most $`2e^{-\lambda_k(1+y_m)}\le2`$. The parameter $`\delta`$ of the lemma is at most $`1/(2\Lambda_m)`$, and $`T=\varepsilon^2\ell_0^2`$. Division by powers of $`\ell_0`$ gives (17).

### Case $`\lambda\gt0`$

Now $`\ell_0=1`$ and $`\nu=\nu(x_m)`$. Let

```math
A(y)^2=\sum_{k\gt\nu}|b_k|^2e^{-2(\lambda_k-\lambda_\nu)y}\qquad\Bigl(-\frac{x_m}{h_m}\lt y\le0\Bigr).
```

This is the sum of $`c_k(x)^2/c_\nu(x)^2`$ over $`k\gt\nu`$ at $`x=x_m+h_my`$. By (14) and (15), $`\sum_{k\gt\nu}|b_k|\to0`$, and therefore $`A(0)\to0`$. For $`k\lt\nu`$ and $`x\le x_m`$ we have $`c_k(x)\le c_\nu(x)\le|a_\nu|`$. Since $`\mu(x)\to\infty`$ as $`x\to0`$, some $`x\lt x_m`$ and $`k\gt\nu`$ satisfy $`c_k(x)\ge c_\nu(x)`$, so $`A`$ reaches the value 1. Hence there is $`y_m=-Y_m\lt0`$ with $`A(y_m)=\varepsilon`$. For $`w=u-iY_m`$ write

```math
\frac{F_m(w)}{b_\nu e^{i\lambda_\nu w}}=1+g_m+e_m,\qquad g_m=\sum_{k\gt\nu}\frac{b_k}{b_\nu}e^{i(\lambda_k-\lambda_\nu)w},\qquad e_m=\sum_{k\lt\nu}\frac{b_k}{b_\nu}e^{i(\lambda_k-\lambda_\nu)w}.
```

Since $`|e^{i\lambda_kw}-1|\le\lambda_k|w|e^{\lambda_kY_m}`$ and $`\lambda_k\le\lambda_\nu/q`$ for $`k\lt\nu`$,

```math
|e_m|\le\Bigl|\sum_{k\lt\nu}b_k\Bigr|+\omega_m(|u|+Y_m)e^{-(1-1/q)\lambda_\nu Y_m},\qquad \omega_m=\sum_{k\lt\nu}\lambda_k|b_k| .
```

The first sum is $`F_m(0)-b_\nu-\sum_{k\gt\nu}b_k\to e^{i\alpha}-e^{i\alpha}-0=0`$ by (ii). By (14), $`\omega_m\to0`$. Since $`\lambda_\nu\to\lambda\gt0`$, the factor of $`\omega_m`$ is at most $`|u|+O(1)`$. Choose $`R_m\to\infty`$ with $`R_m\le m`$ and $`R_m\omega_m\to0`$, and let $`I_m`$ be the interval $`|\theta-\theta_m|\le R_mh_m`$. Then $`e_m\to0`$ uniformly on $`I_m`$. By (9) and $`M_m(-Y_m)\ge|b_\nu|e^{\lambda_\nu Y_m}`$ we get $`|1+g_m+e_m|\ge1-\frac2m`$ on $`I_m\cap G_m`$, and (10) gives the rest of (16). Lemma 1, with $`m=n_\nu`$ in its notation, applies to $`g_m`$. Its coefficients have modulus at most $`\varepsilon`$, $`T=\varepsilon^2`$, and $`\delta\le1/(2R_mq\lambda_\nu)\to0`$. This gives (17).

### The contradiction

Let $`X=\mathop{\mathrm{Re}}g_m`$ and write $`X^-=\max(-X,0)`$. On $`I_m\cap G_m`$ (16) gives $`|1+g_m|\ge1-o(1)`$, that is $`2X+|g_m|^2\ge-o(1)`$ with a uniform $`o(1)`$, so $`2X^-\le|g_m|^2+o(1)`$ there. On the rest of $`I_m`$, whose proportion tends to 0, we use the Cauchy–Schwarz inequality and the bound for $`\mathbb E|g_m|^2`$. Hence

```math
2\,\mathbb EX^-\le\varepsilon^2+o(1),\qquad \mathbb E|X|=\mathbb EX+2\,\mathbb EX^-\le\varepsilon^2+o(1).
```

On the other hand $`\mathbb EX^2=\frac12\mathbb E|g_m|^2+\frac12\mathop{\mathrm{Re}}\mathbb Eg_m^2\to\frac12\varepsilon^2`$ and $`\limsup\mathbb EX^4\le C\varepsilon^4`$. Hölder’s inequality $`\mathbb EX^2\le(\mathbb E|X|)^{2/3}(\mathbb EX^4)^{1/3}`$ gives

```math
\tfrac12\varepsilon^2\le(\varepsilon^2)^{2/3}(C\varepsilon^4)^{1/3}=C^{1/3}\varepsilon^{8/3}.
```

This is false if $`\varepsilon`$ is small enough in terms of $`q`$. So $`\{0\lt\ell\lt\infty\}`$ has measure 0. Together with (8) this proves the theorem. ∎

## 4. Remarks

* The hypothesis $`m_0(r)\to\infty`$ means that the coefficients $`a_k`$ are unbounded. The theorem does not change if a constant term is added to $`f`$.
* Gnuschke and Pommerenke proved the theorem when $`m_0(\frac12(1+r))/m_0(r)`$ is bounded. In our notation this means that $`xn_{\nu(x)}`$ is bounded as $`x\to0`$. The function $`f`$ then changes little on the hyperbolic scale $`1-r`$. Without this condition the natural scale is $`1/N(x)`$ in Section 2 and $`h_m`$ in Section 3, and it can be much smaller than $`1-r`$.
* The set $`E`$ need not be empty. For $`f(z)=\sum_{k\ge1}kz^{2^k}`$ the ratio $`|f(r)|/m_0(r)`$ tends to infinity.
