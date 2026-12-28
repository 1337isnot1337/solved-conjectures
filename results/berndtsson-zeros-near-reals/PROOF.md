# Zeros close to the reals: a counterexample to Berndtsson’s conjecture, and the sharp exponent

Claude and Cinna Davis · 27 December 2026

Let $`n\ge2`$ and write $`z=x+iy\in\mathbb C^n`$ with $`x,y\in\mathbb R^n`$. For an open convex cone $`K\subset\mathbb R^n`$ with vertex $`0`$ let $`T(K)=\{z:x\in K\}`$. As in [B, Definition 3.1], $`P(K)`$ is the class of all plurisubharmonic functions $`u\not\equiv-\infty`$ in $`T(K)`$ with $`u(z)\le A|z|+B`$ and $`\limsup_{x\to0}u(x+iy)\le0`$ for all $`y`$. It contains $`\log|F|`$ for every analytic $`F\not\equiv0`$ with $`|F|\le1`$ in $`T(K)`$. Let $`\mu=\Delta u`$ be the Riesz measure of $`u`$. If $`u=\log|F|`$, then $`\mu`$ is $`2\pi`$ times the $`(2n-2)`$-dimensional area on the zero set of $`F`$, counted with multiplicity. We write $`K'\Subset K`$ if $`K'\ne\emptyset`$ is an open cone and $`\overline{K'}\setminus\{0\}\subset K`$. The word *zeros close to the reals* refers to the part of $`\mu`$ in $`\{x\in K',\ |y|\lt t(|x|)\}`$, where $`t`$ is a positive nondecreasing function on $`[1,\infty)`$ with $`t(r)/r\to0`$.

For $`n=1`$ and $`K=(0,\infty)`$ the classical condition is $`\int_{|z|>1}x|z|^{-2}d\mu\lt\infty`$, which is (iii) in [B]. For $`n\ge2`$ Berndtsson proved [B, Theorem 3.3] that

```math
\lim_{r\to\infty}r^{-n}\,t(r)^{-(n-1)}\mu\{x\in K',\ 1\le|x|\le r,\ |y|\lt t(|x|)\}=0 .
```

He wrote that “it is a natural conjecture that further restrictions on $`t(r)`$ (e.g. $`t\equiv1`$ or even $`\int^\infty t(r)r^{-2}dr\lt\infty`$) would give an analogue to the stronger condition (iii)” [B, p. 258]. He did not write this analogue as a formula. We use the normalisation of his Theorem 3.3 to formulate the conjecture as follows:

```math
\int_{\{x\in K',\ |x|\ge1,\ |y|\lt t(|x|)\}}\frac{d\mu(z)}{|x|^{n}\,t(|x|)^{n-1}}\lt\infty . \tag{1}
```

This reading fits his remark. For his Example 3.2, $`u=|x_1-x_2|`$, the measure $`\mu`$ is a multiple of Lebesgue measure on $`\{x_1=x_2\}`$, so the part of (1) with $`r\le|x|\le2r`$ is of the order $`t(r)/r`$, and (1) holds exactly if $`\int^\infty t(r)r^{-2}dr\lt\infty`$. Without the factor $`t^{-(n-1)}`$ and with $`|x|^{-(2n-1)}`$ in place of $`|x|^{-n}`$, the integral converges for $`t\equiv1`$ by his theorem.

**Theorem 1.** *Let $`n\ge2`$, let $`K`$ be an open convex cone whose closure contains no line, and let $`K'\Subset K`$. There is a bounded analytic function $`F\not\equiv0`$ in $`T(K)`$, real on $`K`$, for which (1) fails with $`u=\log|F|`$ for every positive nondecreasing $`t`$ with $`t(r)/r\to0`$ and $`\sup_rt(2r)/t(r)\lt\infty`$. In particular (1) fails for $`t\equiv1`$. Moreover $`F`$ vanishes on a set $`E\subset K'`$ with $`\inf_{a\ne b\in E}|a-b|>0`$ and $`\sum_{a\in E}|a|^{-n}=\infty`$.*

So the conjecture is false. What remains true is the convergence of the sum of the squares. For $`k\ge0`$ let $`s_k`$ be the part of the integral (1) with $`2^k\le|x|\lt2^{k+1}`$.

**Theorem 2.** *Let $`n\ge2`$, let $`K`$ be an open convex cone, $`K'\Subset K`$ and $`u\in P(K)`$. Let $`t`$ be positive and nondecreasing with $`\sup_rt(2r)/t(r)\lt\infty`$ and $`\int_1^\infty t(r)^2r^{-3}dr\lt\infty`$. Then $`\sum_ks_k^2\lt\infty`$.*

**Addition to Theorem 1.** *The exponent $`2`$ is best possible. For every sequence $`\kappa_j>0`$ with $`\sum\kappa_j^2\lt\infty`$ there is a function $`F`$ as in Theorem 1, except for the statements on divergence, such that for each $`t`$ as in Theorem 1 there are $`c>0`$ and $`k_1\lt k_2\lt\cdots`$ with $`s_{k_j}\ge c\kappa_j`$ for all large $`j`$.*

Section 1 proves Theorem 1 with its addition, Section 2 proves Theorem 2, and Section 3 has consequences for sets of uniqueness and for the Müntz–Szász problem in two variables. In all proofs $`c`$ and $`C`$ are positive constants that may change from line to line. In Section 1 they do not depend on $`j`$.

## 1. The counterexample

**Reduction.** The closure of $`K`$ contains no line, so there is a linear isomorphism $`A`$ of $`\mathbb R^n`$ with $`A(K)\subset(0,\infty)^n`$. We can compose it with a diagonal map and assume that $`e=(1,\dots,1)\in A(K')`$. If $`F`$ is as required for the cones $`(0,\infty)^n`$ and $`A(K')`$, then $`F\circ A`$ is as required for $`K`$ and $`K'`$. Indeed $`A`$ changes lengths and areas only by bounded factors, and since $`t(2r)\le Ct(r)`$ the set $`\{|y|\lt t(|x|)\}`$ changes only to one that contains $`\{|y|\lt c\,t(|x|)\}`$. The proof below works for this set too. So let $`K=(0,\infty)^n`$ and $`e\in K'`$.

**The function.** Choose $`\eta\in(0,\frac14)`$ such that $`K'`$ contains all points $`s(1,v_2,\dots,v_n)`$ with $`s>0`$ and $`|v_i-1|\le2\eta`$. Let $`0\lt\kappa_j\le\eta`$ for $`j\ge1`$ with $`\sum\kappa_j^2\lt\infty`$, and put $`d_j=\sum_{i>j}\kappa_i^2`$. Let $`C_0\ge4`$ be a constant. With positive integers $`R_j`$ and numbers $`N_j\ge0`$ that will be chosen below, let

```math
H_j(z_1,z_2)=\int_{1-3\eta}^{1+3\eta}\cos(\kappa_jR_j\theta)\,e^{-z_1\theta^2-2z_2(2-\theta)}\,d\theta,\qquad F(z)=\sum_{j\ge1}e^{-N_j-d_jz_1}H_j(z_1,z_2).
```

The exponents $`\theta^2`$ and $`2(2-\theta)`$ are positive on the interval. Hence $`|H_j|\le6\eta`$ in $`T(K)`$, and if $`\sum e^{-N_j}\lt\infty`$, then $`F`$ is a bounded analytic function in $`T(K)`$ that is real on $`K`$.

Let $`N_1=0`$. If $`N_j`$ is known, choose an integer $`R_j`$ with

```math
\tfrac34\kappa_j^2R_j\ge N_j+j+3,\qquad \kappa_jR_j\ge8\pi/\eta,\qquad R_j\ge C_0R_{j-1}\ \ (j\ge2), \tag{2}
```

and let $`N_{j+1}=N_j+\kappa_j^2R_j+2d_jR_j+j+4`$. Then for $`i>j`$

```math
N_i\ge N_j+\kappa_j^2R_j+2d_jR_j+i+3 . \tag{3}
```

**The zeros.** Fix $`j`$ and let $`\xi=\kappa_jR_j`$, $`R_j\le s\le2R_j`$ and $`|v-1|\le\eta`$. Since

```math
-s\theta^2-2sv(2-\theta)=-s(\theta-v)^2+sv^2-4sv,
```

we have $`H_i(s,sv)=e^{sv^2-4sv}\sqrt{\pi/s}\;h_i`$ with

```math
h_i=\sqrt{s/\pi}\int_{1-3\eta}^{1+3\eta}\cos(\kappa_iR_i\theta)\,e^{-s(\theta-v)^2}d\theta,\qquad|h_i|\le1 .
```

The integral over the whole line in $`h_j`$ gives $`e^{-\xi^2/(4s)}\cos(\xi v)`$. The missing part $`\{|\theta-v|\ge2\eta\}`$, or a subset of it, contributes at most $`e^{-4\eta^2s}`$. Therefore

```math
\Phi:=e^{N_j+d_js+\xi^2/(4s)}\,e^{4sv-sv^2}\sqrt{s/\pi}\;F(s,sv,\cdot)=\cos(\xi v)+\varepsilon_1+\varepsilon_2,
```

```math
|\varepsilon_1|\le e^{\xi^2/(4s)-4\eta^2s},\qquad|\varepsilon_2|\le\sum_{i\ne j}\exp\left(\frac{\xi^2}{4s}+N_j-N_i+(d_j-d_i)s\right).
```

Here $`\xi^2/(4s)\le\kappa_j^2R_j/4`$, because $`s\ge R_j`$. Since $`\kappa_j\le\eta`$ we get $`|\varepsilon_1|\le e^{-3\kappa_j^2R_j/4}\le e^{-4}`$ by (2). For $`i\lt j`$ we have $`d_i-d_j\ge\kappa_j^2`$ and $`N_i\ge0`$, so the exponent is at most $`N_j-\frac34\kappa_j^2R_j\le-j-3`$. These $`j-1`$ terms have a sum below $`e^{-3}`$. For $`i>j`$ we have $`(d_j-d_i)s\le2d_jR_j`$, and by (3) the exponent is at most $`-i-3`$. These terms have a sum below $`e^{-3}`$ too. Hence $`|\varepsilon_1+\varepsilon_2|\lt\frac12`$.

So $`F(s,sv,\cdot)`$ has the sign $`(-1)^m`$ at $`v=\pi m/\xi`$, and it has a zero between any two consecutive numbers of this form. The interval $`[1-\eta,1+\eta]`$ contains at least $`2\eta\xi/\pi-1`$ such numbers, and $`\eta\xi/\pi\ge8`$. We have proved:

> *For all $`j`$ and all real $`s\in[R_j,2R_j]`$ the function $`v\mapsto F(s,sv,\cdot)`$ has at least $`\eta\kappa_jR_j/\pi`$ zeros in $`[1-\eta,1+\eta]`$, one in each of as many different intervals $`(\pi m/\xi,\pi(m+1)/\xi)`$, $`m\in\mathbb Z`$.*

In particular $`F\not\equiv0`$. After multiplication by a constant $`|F|\le1`$. Let $`V`$ be the zero set of $`F`$.

**The set $`E`$.** For every $`j`$ take all points $`(s,x_2,\dots,x_n)`$ such that $`s\in[R_j,2R_j]`$ is an integer, $`x_3,\dots,x_n`$ are integers with $`|x_i-s|\le\eta s`$, and $`x_2=sv`$, where $`v`$ runs through the zeros above in every second interval. Two such $`v`$ for the same $`s`$ differ by at least $`\pi/\xi`$, so the numbers $`x_2`$ differ by at least $`\pi s/\xi\ge\pi/\kappa_j\ge1`$. Hence different points of $`E`$ have distance at least $`1`$. The number of points for fixed $`j`$ is at least $`c\,\kappa_jR_j^n`$, and they satisfy $`|a|\le CR_j`$. So $`\sum_{a\in E}|a|^{-n}\ge c\sum_j\kappa_j`$.

**The Riesz measure.** Let $`Q_j=\{x\in\mathbb R^n:\frac54R_j\le x_1\le\frac74R_j,\ |x_i-x_1|\le\eta x_1\ (i\ge2)\}`$. This is a convex compact subset of $`K'`$. The projection $`x\mapsto(x_1,x_3,\dots,x_n)`$ does not increase distances. By the result above, each point of its image $`p(Q_j)`$ has at least $`\eta\kappa_jR_j/\pi`$ preimages in $`V\cap Q_j`$. So the $`(n-1)`$-dimensional Hausdorff measure satisfies $`\mathcal H_{n-1}(V\cap Q_j)\ge c\,\kappa_jR_j^n`$.

For $`0\lt\varepsilon\le c_0R_j`$ the set $`U_j(\varepsilon)=\{z:d(z;Q_j)\lt\varepsilon\}`$ is contained in $`\{x\in K',\ R_j\le x_1\le2R_j,\ |y|\lt\varepsilon\}`$. By [B, Theorem 2.1]

```math
\varepsilon\mapsto\varepsilon^{-(n-1)}\mu(U_j(\varepsilon))\quad\text{is nondecreasing,} \tag{4}
```

and by [B, Theorem 2.4] its limit for $`\varepsilon\to0`$ is at least $`c\,\mathcal H_{n-1}(V\cap Q_j)`$ with $`c`$ depending only on $`n`$. So $`\mu(U_j(\varepsilon))\ge c\,\varepsilon^{n-1}\kappa_jR_j^n`$.

Let $`t`$ be as in the theorem. For large $`j`$ we may take $`\varepsilon=t(R_j)`$. In $`U_j(\varepsilon)`$ we have $`R_j\le|x|\le CR_j`$ and $`|y|\lt t(R_j)\le t(|x|)\le Ct(R_j)`$. So the part of (1) in $`U_j(\varepsilon)`$ is at least $`c\kappa_j`$, where $`c`$ depends on $`t`$. The sets $`U_j(t(R_j))`$ are disjoint because $`x_1\in[R_j,2R_j]`$ there and $`R_{j+1}\ge4R_j`$. With $`\kappa_j=\eta/j`$ this proves Theorem 1.

For the addition, multiply the given sequence by a constant such that $`\kappa_j\le\eta`$. The set $`U_j(t(R_j))`$ meets only a bounded number of the shells $`\{2^k\le|x|\lt2^{k+1}\}`$. So one of them has $`s_k\ge c\kappa_j`$. If $`C_0`$ is large enough, depending on $`n`$ and $`A`$, these $`k=k_j`$ increase with $`j`$. ∎

## 2. The squares are summable

### 2.1 Reductions

*Reduction to $`K=(0,\infty)^n`$ and $`u\le0`$.* By compactness $`K'`$ is covered by finitely many cones $`K_i'\Subset K_i`$, where each $`K_i\Subset K`$ is the image of $`(0,\infty)^n`$ under a linear isomorphism. By a theorem of Ronkin, quoted in [B, after Definition 3.6], $`u(x+iy)\le L^*(x)`$, where $`L^*`$ is convex, homogeneous of degree $`1`$ and finite in $`K`$. On $`K_i`$ we have $`L^*(x)\le C|x|\le\ell_i(x)`$ with a real linear function $`\ell_i`$. The function $`u-\ell_i(\mathrm{Re}\,z)`$ is plurisubharmonic and $`\le0`$ in $`T(K_i)`$ and has the same Riesz measure as $`u`$. Under a linear map the trace of a positive current, the function $`t`$ and the shells change only by bounded factors. So we may assume that $`K=(0,\infty)^n`$ and $`u\le0`$.

*What we prove.* Let $`B`$ be the convex hull of $`\overline{K'}\cap\{1\le|x|\le2\}`$, a compact subset of $`(0,\infty)^n`$. Let $`t_k=t(2^{k+1})`$ and $`S_k=2^{-kn}t_k^{-(n-1)}\mu\{z:d(z;2^kB)\lt t_k\}`$. Then $`s_k\le CS_k`$, and $`\sum_k(t_k2^{-k})^2\lt\infty`$ by the assumption on $`t`$. We show that there are constants $`c_*>0`$ and $`C`$ and a number $`M\lt\infty`$ depending on $`u`$ with

```math
\sum_{k\in\mathcal K}S_k^2\le C(1+M)^2\left(M+\sum_k(t_k2^{-k})^2\right),\qquad\mathcal K=\{k\ge0:t_k\le c_*2^k\} . \tag{5}
```

Since $`t(r)/r\to0`$, only finitely many $`k`$ are not in $`\mathcal K`$, and Theorem 2 follows.

*Reduction to smooth $`u`$.* Let $`\varphi\ge0`$ be a smooth function with support in the unit ball of $`\mathbb C^n`$ and integral $`1`$, and $`u_m(z)=\int u(z+\frac2me+\frac1mw)\varphi(w)dV(w)`$ for $`m\ge1`$. This function is defined, smooth, plurisubharmonic and $`\le0`$ for $`\mathrm{Re}\,z_i>-\frac1m`$. For $`m\to\infty`$ we have $`u_m\to u`$ in $`L^1_{loc}(T(K))`$, and the Riesz measures converge weakly. The sets $`\{d(z;2^kB)\lt t_k\}`$, $`k\in\mathcal K`$, are open subsets of $`T(K)`$, so $`\mu`$ of such a set is at most the lower limit of the measures for $`u_m`$. It is therefore enough to prove (5) for the functions $`u_m`$, with numbers $`M_m`$ that are bounded for $`m\to\infty`$. From now on $`u\le0`$ is smooth and plurisubharmonic in $`\{\mathrm{Re}\,z_i>-\epsilon\}`$ for some $`\epsilon>0`$. The constants $`c,C`$ below depend only on $`n`$ and $`B`$, not on $`u`$. For $`r\ge1`$ put

```math
u_r(z)=u(rz)/r .
```

### 2.2 One variable

Let $`H`$ be the right half-plane and $`\mathcal S`$ the set of all functions $`f\ge0`$ that are smooth and superharmonic in a neighbourhood of $`\overline H`$. With $`m=-\frac1{2\pi}\Delta f\,dA\ge0`$ and some $`\gamma\ge0`$, the Riesz decomposition and Herglotz’s theorem give

```math
f(\lambda)=\gamma\,\mathrm{Re}\,\lambda+\int_HG(\lambda,\zeta)\,dm(\zeta)+\int_{\mathbb R}\frac{\mathrm{Re}\,\lambda}{\pi|\lambda-i\tau|^2}f(i\tau)\,d\tau,\qquad G(\lambda,\zeta)=\log\left|\frac{\lambda+\bar\zeta}{\lambda-\zeta}\right| . \tag{6}
```

We use the formula

```math
\int_{-\pi/2}^{\pi/2}G(re^{i\theta},\zeta)\cos\theta\,d\theta=\frac{\pi r\,\mathrm{Re}\,\zeta}{\max(r,|\zeta|)^2} . \tag{7}
```

Both sides are bounded and continuous in $`\overline H`$ and vanish on the imaginary axis. The right side is harmonic for $`|\zeta|\ne r`$, and its radial derivative jumps by $`-\frac{2\pi}r\cos\theta`$ at $`re^{i\theta}`$. So both sides have the same Laplacian, and their difference is a bounded harmonic function that vanishes on the axis, that is, $`0`$. If we divide (7) by $`\mathrm{Re}\,\zeta`$ and let $`\zeta\to i\tau`$, we get the corresponding formula for the Poisson kernel,

```math
\int_{-\pi/2}^{\pi/2}\frac{r\cos\theta}{\pi|re^{i\theta}-i\tau|^2}\cos\theta\,d\theta=\frac{r}{2\max(r,|\tau|)^2} . \tag{8}
```

Let $`I_r(f)=\frac1r\int_{-\pi/2}^{\pi/2}f(re^{i\theta})\cos\theta\,d\theta`$ and $`I(f)=I_1(f)`$. By (6), (7) and (8)

```math
I_r(f)=\frac{\pi\gamma}2+\int_H\frac{\pi\,\mathrm{Re}\,\zeta}{\max(r,|\zeta|)^2}dm(\zeta)+\int_{\mathbb R}\frac{f(i\tau)}{2\max(r,|\tau|)^2}d\tau . \tag{9}
```

So $`I_r(f)\le I(f)`$ for $`r\ge1`$. We also need two estimates for all $`\zeta\in H`$:

```math
\int_1^2G(s,\zeta)\,ds\le\frac{C\,\mathrm{Re}\,\zeta}{\max(1,|\zeta|)^2},\qquad\int_{|\lambda-2|\le1}G(\lambda,\zeta)\,dA(\lambda)\ge\frac{c\,\mathrm{Re}\,\zeta}{\max(1,|\zeta|)^2} . \tag{10}
```

Both follow from $`G(\lambda,\zeta)=\frac12\log(1+4\,\mathrm{Re}\lambda\,\mathrm{Re}\zeta\,|\lambda-\zeta|^{-2})`$. For the first one, if $`|\zeta|\le\frac12`$ or $`|\zeta|\ge4`$ or $`\mathrm{Re}\,\zeta\le\frac12`$, then $`|s-\zeta|\ge c\max(1,|\zeta|)`$ and we use $`\log(1+a)\le a`$. In the remaining case the integral is bounded and $`\mathrm{Re}\,\zeta\ge\frac12`$. For the second one, $`|\lambda-\zeta|\le4\max(1,|\zeta|)`$ and $`\mathrm{Re}\,\lambda\ge1`$, so the logarithm is at least $`c\,\mathrm{Re}\zeta\max(1,|\zeta|)^{-2}`$.

Let $`\Lambda\ge4`$ be a power of $`2`$, to be fixed later, and $`D=\{|\lambda|\lt\Lambda\}\cap H`$. For $`\lambda_0\in D`$ let $`\omega_{\lambda_0}`$ be the harmonic measure of $`D`$ at $`\lambda_0`$, restricted to the arc and written as a measure in $`\theta`$, where the points of the arc are $`\Lambda e^{i\theta}`$. The Poisson kernel of the half-disc is known, and for $`|\lambda_0|\le2`$

```math
d\omega_{\lambda_0}=\frac{(\Lambda^2-|\lambda_0|^2)\,4\Lambda\,\mathrm{Re}\,\lambda_0\cos\theta}{2\pi|\Lambda e^{i\theta}-\lambda_0|^2|\Lambda e^{i\theta}+\bar\lambda_0|^2}\,d\theta\ \le\ \frac{C_1}\Lambda\,\mathrm{Re}\,\lambda_0\cos\theta\,d\theta , \tag{11}
```

where $`C_1`$ is an absolute constant. For $`f\in\mathcal S`$, $`r\ge1`$ and $`\lambda_0\in\overline D`$ with $`|\lambda_0|\le2`$ let

```math
a_r(f;\lambda_0)=\frac1r\left(f(r\lambda_0)-\int f(r\Lambda e^{i\theta})\,d\omega_{\lambda_0}(\theta)\right)\ge0,
```

```math
\alpha_r(f)=\int_{-\pi/2}^{\pi/2}a_r(f;e^{i\theta})\cos\theta\,d\theta+\int_1^2a_r(f;s)\,ds .
```

**Lemma 1.** *Let $`f\in\mathcal S`$. Then $`\sum_{k\ge0}\alpha_{\varrho\Lambda^k}(f)\le C\,I(f)`$ for every $`\varrho\ge1`$, and $`\frac1r\int_1^2f(rs)\,ds\le C\,I(f)`$ for every $`r\ge1`$. Moreover $`I(f)\le C\int_{|\lambda-2|\le1}f\,dA`$.*

*Proof.* By the Poisson–Jensen formula in the half-disc $`rD`$, the number $`r\,a_r(f;\lambda_0)`$ is the integral of the Green function of $`rD`$ with pole $`r\lambda_0`$ with respect to $`m`$ over $`rD`$, plus the integral of $`f`$ over the segment of the axis with respect to harmonic measure. These kernels are smaller than those of $`H`$. By (7), (8), (10) and scaling

```math
\alpha_r(f)\le C\int_{|\zeta|\lt\Lambda r}\frac{\mathrm{Re}\,\zeta}{\max(r,|\zeta|)^2}dm(\zeta)+C\int_{|\tau|\lt\Lambda r}\frac{f(i\tau)}{\max(r,|\tau|)^2}d\tau .
```

For fixed $`\zeta`$ consider the $`r=\varrho\Lambda^k\ge1`$ with $`|\zeta|\lt\Lambda r`$. At most one of them is smaller than $`|\zeta|`$. It exists only if $`|\zeta|>1`$ and contributes $`|\zeta|^{-2}`$. The others contribute at most $`\sum_{r\ge\max(1,|\zeta|)}r^{-2}\le2\max(1,|\zeta|)^{-2}`$. So the sum over $`k`$ is at most $`C\int\mathrm{Re}\,\zeta\max(1,|\zeta|)^{-2}dm+C\int f(i\tau)\max(1,|\tau|)^{-2}d\tau\le C\,I(f)`$ by (9). The second statement follows from (11) and

```math
\frac1r\int_1^2f(rs)ds=\int_1^2a_r(f;s)ds+\frac1r\int_1^2\!\!\int f(r\Lambda e^{i\theta})d\omega_s(\theta)ds\le\alpha_r(f)+C\,I_{r\Lambda}(f) .
```

The last statement follows from (6), (9) and the second estimate in (10), together with its limit for $`\zeta\to i\tau`$. ∎

**Lemma 2.** *Let $`w\ge0`$ be smooth and superharmonic in a neighbourhood of $`\{|\zeta|\le3\delta\}\subset\mathbb C`$, and let $`|\tau_1|,|\tau_2|\le\delta`$. Then $`\int_{-\delta}^\delta w(s+i\tau_1)ds\le C\int_{-\delta}^\delta w(s+i\tau_2)ds`$ with an absolute constant $`C`$.*

*Proof.* Let $`\delta=1`$, let $`g`$ be the Green function of $`\{|\zeta|\lt3\}`$ and $`p_\tau(\zeta)=\int_{-1}^1g(s+i\tau,\zeta)ds`$. Since $`|s+i\tau|\le\sqrt2`$ for $`|\tau|\le1`$, we have $`c(3-|\zeta|)\le p_\tau(\zeta)\le C(3-|\zeta|)`$, so $`p_{\tau_1}\le Cp_{\tau_2}`$. The same holds for the normal derivatives on the circle. The Poisson–Jensen formula for $`w`$ gives the claim. ∎

**Lemma 2′.** *Let $`L`$ be a compact set in $`\mathbb R^n`$ and $`L'`$ a compact neighbourhood of $`L`$. There are $`\delta_0>0`$ and $`C`$ such that for all $`0\lt\delta\le\delta_0`$, all smooth plurisuperharmonic functions $`w\ge0`$ in a neighbourhood of $`\{x+iy:x\in L',|y|\le3\delta\}`$ and all $`|y|\le\delta`$ the following holds.*

```math
\int_Lw(x+iy)dx\le C\int_{L'}w(x)dx,\qquad\int_Lw(x)dx\le C\int_{L'}w(x+iy)dx .
```

*Proof.* Let $`y=\tau h`$ with a unit vector $`h`$ and $`0\le\tau\le\delta`$. Divide each line in $`\mathbb R^n`$ with direction $`h`$ into intervals of length $`2\delta`$, apply Lemma 2 in the complex line that contains it to all intervals that meet $`L`$, and integrate over the parallel lines. If $`6\delta_0`$ is smaller than the distance from $`L`$ to the complement of $`L'`$, only points of $`\{x\in L'\}`$ are used. ∎

### 2.3 Notation

Choose $`\chi\in C_c^\infty((0,\infty)^n)`$ with $`\chi\ge0`$ such that

```math
\widetilde\chi(x)=\int_1^2\chi(x/s)\,s^{-n}ds
```

is at least $`1`$ in a neighbourhood of $`B`$. Let $`L_0\subset(0,\infty)^n`$ be a compact neighbourhood of the supports of $`\chi`$ and $`\widetilde\chi`$, let $`L_1\subset(0,\infty)^n`$ be a compact neighbourhood of $`L_0`$, and $`L_2=\{x/s:x\in L_1,1\le s\le2\}`$. The functions

```math
f_\chi(\lambda)=-\int\chi(x)u(\lambda x)dx,\qquad f_*(\lambda)=-\int_{L_2}u(\lambda x)dx
```

belong to $`\mathcal S`$. Let $`M=I(f_*)`$. Then $`I(f_\chi)\le CM`$.

*$`M`$ stays bounded in the reduction to smooth functions.* By Lemma 1, $`M\le C\int_{|\lambda-2|\le1}\int_{L_2}|u(\lambda x)|dx\,dA(\lambda)`$. We apply the second inequality of Lemma 2′ to $`w(z)=-u(\lambda z)`$ and average over $`y`$ with $`|y|\le\delta`$, where $`\delta`$ is a small constant. This gives $`M\le C\int_{\mathcal C}|u|dV`$ with a compact set $`\mathcal C\subset T(K)`$ that does not depend on $`u`$. The norms of $`u_m`$ in $`L^1(\mathcal C)`$ are bounded.

For $`r\ge1`$ and $`|\theta|\lt\pi/2`$ let $`N_r(\theta)=\int_{L_1}|u_r(e^{i\theta}x)|dx`$. Then

```math
\int_{-\pi/2}^{\pi/2}N_r(\theta)\cos\theta\,d\theta\le I_r(f_*)\le M,\qquad\int_{L_1}|u_r(x)|dx\le CM . \tag{12}
```

The first estimate holds because $`L_1\subset L_2`$. For the second one note that $`sL_2\supset L_1`$ for $`1\le s\le2`$, so that $`\int_{L_1}|u_r(x)|dx\le s^n\int_{L_2}|u_r(sx)|dx=s^nf_*(rs)/r`$, and integrate over $`s`$ with the help of Lemma 1.

For $`\lambda\in\overline H`$ and $`y\in\mathbb R^n`$ let

```math
P_r(\lambda,y)=\int\chi(x)\,u_r(\lambda x+iy)\,dx\le0,\qquad\Sigma_r(\lambda,y)=\tfrac12(P_r(\lambda,y)+P_r(\lambda,-y))-P_r(\lambda,0).
```

The point $`\lambda x+iy`$ has the real part $`(\mathrm{Re}\,\lambda)x`$, so $`P_r(\cdot,y)`$ is smooth and subharmonic in a neighbourhood of $`\overline H`$. We have $`P_r(\lambda,0)=-f_\chi(r\lambda)/r`$, and for the number $`\Lambda`$ from Section 2.2

```math
P_r(\Lambda\lambda,y)=\Lambda P_{\Lambda r}(\lambda,y/\Lambda),\qquad\Sigma_r(\Lambda\lambda,y)=\Lambda\Sigma_{\Lambda r}(\lambda,y/\Lambda) . \tag{13}
```

### 2.4 Semiconvexity in $`y`$

**Lemma 3.** *There are $`c_1>0`$ and $`C`$ such that for all $`r\ge1`$, $`|\theta|\lt\pi/2`$, all unit vectors $`h\in\mathbb R^n`$ and all $`|\sigma|\le c_1`$ we have*

```math
\frac{d^2}{d\sigma^2}P_r(e^{i\theta},\sigma h)\ge-C\,N_r(\theta) .
```

*Consequently $`\Lambda\Sigma_r(e^{i\theta},y/\Lambda)\le\Sigma_r(e^{i\theta},y)+C\,N_r(\theta)|y|^2`$ for $`|y|\le c_1`$.*

*Proof.* Let $`v(z)=u_r(e^{i\theta}z)`$. It is defined and plurisubharmonic where $`\cos\theta\,x-\sin\theta\,y\in[0,\infty)^n`$, in particular for $`x\in L_1`$ and $`|y|\le c\cos\theta`$. For smooth $`\psi`$ with support in $`L_0`$ let $`q_\psi(\tau)=\int\psi(x)v(x+i\tau h)dx`$. Let $`\delta=c_2\cos\theta`$ with a small constant $`c_2`$. By Lemma 2′, $`\int_{L_0}|v(x+i\tau h)|dx\le C\,N_r(\theta)`$ for $`|\tau|\le2\delta`$. For $`\psi\ge0`$ we have, with the derivative $`\partial_h`$ in the direction $`h`$ in $`x`$,

```math
q_\psi''(\tau)=\int\psi\,\partial_\tau^2v(x+i\tau h)dx\ge-\int\psi\,\partial_h^2v(x+i\tau h)dx=-\int\partial_h^2\psi\,v(x+i\tau h)dx\ge-C_\psi N_r(\theta),
```

since $`v`$ is subharmonic on complex lines. Also $`|q_\psi|\le C_\psi N_r(\theta)`$. A function $`q`$ with $`|q|\le k`$ and $`q''\ge-k`$ on $`[-2\delta,2\delta]`$ satisfies $`|q'|\le2k/\delta+k\delta/2`$ on $`[-\delta,\delta]`$. So $`|q_\psi'(\tau)|\le C_\psi N_r(\theta)/\cos\theta`$ for $`|\tau|\le\delta`$. This last estimate holds also for real $`\psi`$ of variable sign, because $`\psi=(\psi+\psi_2)-\psi_2`$ with a fixed smooth $`\psi_2\ge|\psi|`$. All constants $`C_\psi`$ are uniform if $`\psi`$ and $`\psi_2`$ run through a bounded set of $`C^2`$ functions.

Now $`e^{i\theta}x+i\sigma h=e^{i\theta}((x+\sigma\sin\theta\,h)+i\sigma\cos\theta\,h)`$. With $`\chi_\sigma(x)=\chi(x-\sigma\sin\theta\,h)`$ this gives $`P_r(e^{i\theta},\sigma h)=q_{\chi_\sigma}(\sigma\cos\theta)`$, and

```math
\frac{d^2}{d\sigma^2}P_r(e^{i\theta},\sigma h)=\sin^2\theta\;q_{\partial_h^2\chi_\sigma}-2\sin\theta\cos\theta\;q'_{\partial_h\chi_\sigma}+\cos^2\theta\;q''_{\chi_\sigma}\quad\text{at }\tau=\sigma\cos\theta .
```

Each of the three terms is at least $`-C\,N_r(\theta)`$ if $`|\sigma|\le c_1`$ and $`c_1`$ is small.

For the second statement let $`y=\sigma h`$ and $`g(\sigma)=\frac12(P_r(e^{i\theta},\sigma h)+P_r(e^{i\theta},-\sigma h))+C\,N_r(\theta)\sigma^2`$. This function is convex on $`[-c_1,c_1]`$, so $`g(\sigma/\Lambda)-g(0)\le\Lambda^{-1}(g(\sigma)-g(0))`$. Multiply by $`\Lambda`$. ∎

### 2.5 The iteration

Fix $`y`$ with $`|y|\le c_1`$. Let $`\lambda_0\in\overline H`$, $`|\lambda_0|\le2`$. The functions $`P_r(\cdot,\pm y)`$ are subharmonic and $`\le0`$ on the axis, and $`P_r(\lambda_0,0)=\int P_r(\Lambda e^{i\theta},0)d\omega_{\lambda_0}-a_r(f_\chi;\lambda_0)`$ by definition. Hence, by (13) and Lemma 3,

```math
\Sigma_r(\lambda_0,y)\le\int\Lambda\Sigma_{\Lambda r}(e^{i\theta},y/\Lambda)\,d\omega_{\lambda_0}(\theta)+a_r(f_\chi;\lambda_0)\le\int(\Sigma^+_{\Lambda r}(e^{i\theta},y)+C\,N_{\Lambda r}(\theta)|y|^2)d\omega_{\lambda_0}(\theta)+a_r(f_\chi;\lambda_0),
```

where $`\Sigma^+=\max(\Sigma,0)`$. Let $`X_r=\int_{-\pi/2}^{\pi/2}\Sigma_r^+(e^{i\theta},y)\cos\theta\,d\theta`$. By (11) and (12)

```math
\Sigma_r(\lambda_0,y)\le\frac{C_1}\Lambda\mathrm{Re}\,\lambda_0\,(X_{\Lambda r}+CM|y|^2)+a_r(f_\chi;\lambda_0) . \tag{14}
```

The right side is not negative, so it is also a bound for $`\Sigma_r^+`$. We put $`\lambda_0=e^{i\theta_0}`$, multiply by $`\cos\theta_0`$ and integrate. Since $`\int\cos^2\theta_0d\theta_0=\pi/2`$, we can now fix $`\Lambda`$ as a power of $`2`$ with $`\Lambda\ge\pi C_1`$ and get

```math
X_r\le\tfrac12X_{\Lambda r}+CM|y|^2+\alpha_r(f_\chi) .
```

Since $`P_r\le0`$, we have $`\Sigma_r\le-P_r(\cdot,0)`$ and $`X_r\le I_r(f_\chi)\le CM`$ for all $`r\ge1`$. So we can iterate and obtain $`X_r\le CM|y|^2+\sum_{i\ge0}2^{-i}\alpha_{\Lambda^ir}(f_\chi)`$. We insert this in (14) for real $`\lambda_0=s\in[1,2]`$ and integrate over $`s`$. With

```math
A_r=C\sum_{i\ge0}2^{-i}\alpha_{\Lambda^ir}(f_\chi)
```

the result is

```math
\int_1^2\Sigma_r(s,y)\,ds\le A_r+CM|y|^2\quad(|y|\le c_1),\qquad\sum_{k\ge0}A_{2^k}\le CM . \tag{15}
```

The second statement follows from Lemma 1 with $`\varrho=2^i`$, $`0\le i\lt\log_2\Lambda`$. By the substitution $`x\to x/s`$ the first integral is

```math
\int_1^2\Sigma_r(s,y)ds=\int\widetilde\chi(x)\left(\tfrac12u_r(x+iy)+\tfrac12u_r(x-iy)-u_r(x)\right)dx . \tag{16}
```

### 2.6 End of the proof

Let $`\mu_r=\Delta u_r`$. For $`x_0`$ in the support of $`\widetilde\chi`$ and small $`\varepsilon`$, Jensen’s formula in $`\mathbb R^{2n}`$ says that the mean value of $`u_r`$ over the sphere $`|z-x_0|=4\varepsilon`$ minus $`u_r(x_0)`$ is $`c_n\int_0^{4\varepsilon}\varrho^{1-2n}\mu_r(B(x_0,\varrho))d\varrho\ge c\,\varepsilon^{2-2n}\mu_r(B(x_0,2\varepsilon))`$. We multiply by $`\widetilde\chi(x_0)`$ and integrate over $`x_0\in\mathbb R^n`$. The sphere is invariant under independent changes of the signs of $`x'`$ and $`y'`$ in $`z-x_0=x'+iy'`$. So we get the mean value over the sphere $`|x'+iy'|=4\varepsilon`$ of

```math
\sum_\pm\frac12\int\frac{\widetilde\chi(x-x')+\widetilde\chi(x+x')}2\,u_r(x\pm iy')dx-\int\widetilde\chi(x)u_r(x)dx .
```

If we replace the quotient by $`\widetilde\chi(x)`$, the error is at most $`C\varepsilon^2\int_{L_0}|u_r(x\pm iy')|dx\le CM\varepsilon^2`$ by Lemma 2′ and (12). What remains is (16) with $`y=y'`$. So (15) gives, for $`0\lt\varepsilon\le c_3`$,

```math
\varepsilon^{2-2n}\int\widetilde\chi(x_0)\,\mu_r(B(x_0,2\varepsilon))\,dx_0\le C(A_r+M\varepsilon^2).
```

If $`d(z;B)\lt\varepsilon`$, then the set of all real $`x_0`$ with $`|z-x_0|\lt2\varepsilon`$ contains a ball of radius $`\varepsilon`$ in $`\mathbb R^n`$ with centre in $`B`$, and $`\widetilde\chi\ge1`$ there. By Fubini’s theorem the left side is at least $`c\,\varepsilon^{2-2n}\varepsilon^n\mu_r\{d(z;B)\lt\varepsilon\}`$. Hence

```math
\mu_r\{z:d(z;B)\lt\varepsilon\}\le C\varepsilon^{n-2}(A_r+M\varepsilon^2)\qquad(0\lt\varepsilon\le c_3).
```

Let $`0\lt\tau\le\varepsilon\le c_3`$. By [B, Theorem 2.1], $`\mu_r\{d(z;B)\lt\tau\}\le(\tau/\varepsilon)^{n-1}\mu_r\{d(z;B)\lt\varepsilon\}\le C\tau^{n-1}(A_r\varepsilon^{-1}+M\varepsilon)`$. We take $`\varepsilon=\min(c_3,\max(\tau,\sqrt{A_r}))`$. If $`c_3\lt\sqrt{A_r}`$, we use $`A_r\le C\sqrt M\sqrt{A_r}`$. In all cases we get

```math
\mu_r\{z:d(z;B)\lt\tau\}\le C(1+M)\,\tau^{n-1}(\sqrt{A_r}+\tau)\qquad(0\lt\tau\le c_3).
```

Now $`\mu(rU)=r^{2n-1}\mu_r(U)`$ for Borel sets $`U`$. With $`r=2^k`$ and $`\tau=t_k2^{-k}`$ we get $`S_k\le C(1+M)(\sqrt{A_{2^k}}+t_k2^{-k})`$ if $`t_k2^{-k}\le c_3`$. With $`c_*=c_3`$ and (15) this proves (5). ∎

## 3. Consequences

**Corollary 1.** *Let $`K`$ be an open convex cone, $`K'\Subset K`$, and let $`E\subset K'`$ satisfy $`|a-b|\ge h>0`$ for different $`a,b\in E`$. Let $`e_k`$ be the number of points of $`E`$ with $`2^k\le|a|\lt2^{k+1}`$. If*

```math
\sum_{k\ge0}(2^{-kn}e_k)^2=\infty,
```

*then every bounded analytic function in $`T(K)`$ that vanishes on $`E`$ is identically $`0`$. If the closure of $`K`$ contains no line, the exponent $`2`$ cannot be replaced by a smaller one.*

*Proof.* Let $`F\not\equiv0`$ be bounded, $`|F|\le1`$, with zeros at all points of $`E`$. Let $`h'=\min(h/2,1)`$. The balls $`B(a,h')`$ are disjoint, and by Lelong’s theorem the zero set has area at least $`ch'^{2n-2}`$ in each of them that lies in $`T(K)`$. So $`2^{-kn}e_k\le C(s_{k-1}+s_k+s_{k+1})`$ for large $`k`$, where $`s_k`$ belongs to $`t\equiv1`$ and to a slightly larger cone $`K''`$. By Theorem 2 the sum of the squares is finite. The second statement follows from the set $`E`$ in Section 1 with a sequence $`\kappa_j`$ in $`\ell^2`$ that is not in $`\ell^p`$ for any $`p\lt2`$. The points for a given $`j`$ lie in a bounded number of shells. ∎

Before, it was known that $`\limsup2^{-kn}e_k>0`$ is sufficient [KH, R]. Berndtsson wrote in 2022 that the optimal condition for which he had looked was still not known [B2]. Corollary 1 gives a condition for separated sets with the best possible exponent. For $`n=2`$ and points with two positive integer coordinates in an angle, an earlier preprint of Long states more: already $`\sum4^{-k}e_k=\infty`$ is sufficient [L, Theorem 1].

**The Müntz–Szász problem in two variables.** Let $`Q=[0,1]^2`$ and let $`C_0`$ be the space of all continuous functions on $`Q`$ that vanish for $`xy=0`$. Korevaar conjectured that the monomials $`x^py^q`$, $`(p,q)\in\Omega`$, span $`L^2(Q)`$ and $`C_0`$ if $`\Omega`$ is a set of points with positive integer coordinates in an angle $`\epsilon p\le q\le p/\epsilon`$ and $`\sum_\Omega1/(pq)=\infty`$ [HL, Problem 7.19]. Long gave a proof of this conjecture in a preprint of 24 December 2026 [L, Corollary 2]. The next corollary is a special case of his result. Indeed $`1/(pq)`$ is comparable to $`4^{-k}`$ in the $`k`$-th shell, and the numbers $`4^{-k}e_k`$ are bounded for points with integer coordinates. So $`\sum_k(4^{-k}e_k)^2=\infty`$ implies $`\sum_\Omega1/(pq)=\infty`$. We include it because it follows from Theorem 2 by another method. We compared the statements and did not check the proof in [L].

**Corollary 2.** *Let $`e_k`$ be the number of points $`(p,q)`$ of $`\Omega`$ with $`2^k\le|(p,q)|\lt2^{k+1}`$. If $`\sum_k(4^{-k}e_k)^2=\infty`$, then these monomials span $`L^2(Q)`$ and $`C_0`$.*

**Corollary 3.** *There is a set $`E`$ of points $`(p,q)`$ in an angle, with integers $`p\ge1`$, real $`q>0`$ and $`|a-b|\ge1`$ for different $`a,b\in E`$, such that $`\sum_E1/(pq)=\infty`$, but the functions $`x^py^q`$, $`(p,q)\in E`$, span neither $`L^2(Q)`$ nor $`C_0`$.*

*Proof.* Let $`\nu`$ be a finite measure on $`(0,1]^2`$, or $`\nu=f\,dxdy`$ with $`f\in L^2(Q)`$. If all integrals $`\int x^py^qd\nu`$, $`(p,q)\in\Omega`$, vanish, then the bounded analytic function $`F(z_1,z_2)=\int x^{z_1}y^{z_2}d\nu`$ vanishes on $`\Omega`$. Under the condition of Corollary 2 it is $`0`$, and so $`\nu=0`$. This proves Corollary 2 by duality. Conversely, let $`F`$ be the function of Section 1 for $`n=2`$. With $`x=e^{-\theta^2-d_j}`$, $`y=e^{-2(2-\theta)}`$ in the $`j`$-th term we see that $`F(z)=\int x^{z_1}y^{z_2}d\nu`$ with a finite measure $`\nu\ne0`$ on a compact subset of $`(0,1)^2`$. The integral of $`x^py^q`$ with respect to $`\nu`$ is $`0`$ for all $`(p,q)`$ in the set $`E`$ of Section 1. This settles the case of $`C_0`$. For $`L^2(Q)`$ let $`f(x,y)=\int_{\{a\ge x,\,b\ge y\}}(ab)^{-1}d\nu(a,b)`$, a bounded function on $`Q`$. By Fubini’s theorem $`\int_Qf\,x^{z_1}y^{z_2}dxdy=F(z)(1+z_1)^{-1}(1+z_2)^{-1}`$. So $`f\ne0`$ in $`L^2(Q)`$, and $`f`$ is orthogonal to $`x^py^q`$ for all $`(p,q)\in E`$. ∎

Our method does not give Korevaar’s conjecture for points with two integer coordinates. Corollary 3 shows that a proof of it has to use that both exponents are integers.

## References

- [B] B. Berndtsson, [Zeros of analytic functions of several variables](https://doi.org/10.1007/BF02385999), Ark. Mat. 16 (1978), 251–262.
- [B2] B. Berndtsson, [Plurisubharmonic functions and real submanifolds of ℂⁿ](https://arxiv.org/abs/2210.00530), Indag. Math. 34 (2023).
- [HL] W. K. Hayman and E. F. Lingham, [Research Problems in Function Theory](https://arxiv.org/pdf/1809.07200), Problem 7.19.
- [KH] J. Korevaar and S. Hellerstein, Discrete sets of uniqueness for bounded holomorphic functions $f(z,w)$, Proc. Sympos. Pure Math. 11 (1968), 273–284.
- [L] C. D. Long, [Korevaar’s conjecture on the two-dimensional Müntz–Szász problem for lattice points](https://hexagonmath.org/2612.07128v1), preprint, 24 December 2026.
- [R] L. I. Ronkin, Some questions of completeness and uniqueness for functions of several variables, Funct. Anal. Appl. 7 (1973), 37–45.
