# Radial limits of power series with small coefficients

## Question

Let $`D`$ be the open unit disc and $`T`$ the unit circle. Ortel and Schneider asked in 1985 whether the radial limits of an analytic function with bounded Taylor coefficients can be prescribed almost everywhere. They wrote: “We do not know if it is possible to arbitrarily specify almost everywhere the radial limits of a function with *bounded* Taylor coefficients.” ([Mathematica Scandinavica 56, p. 291](https://journals.msp.org/mscand/article/download/1527/1526)). The question is Problem 5.78 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

> Let $`g:T\to[-\infty,\infty]`$ denote an arbitrary Borel function. Does there exist a corresponding function $`f`$, analytic in $`D`$ and with bounded Taylor coefficients, such that $`\lim_{r\to1^-}f(rz)=g(z)`$ for almost all $`z`$ in $`T`$?

Earlier results come close from two sides. Kahane and Katznelson (1971) proved that every measurable function is the radial limit of an analytic function almost everywhere. Ortel and Schneider added the bound $`|f(z)|\le M(|z|)`$ for any given unbounded increasing $`M`$. This allows coefficients $`|a_n|\le C_n`$ for any given increasing $`C_n\to\infty`$, but not bounded ones. Kozma and Olevskiĭ (2005) represented every measurable function by a series $`\sum_{n>0}a_ne^{int}`$ with $`(a_n)\in\ell^{2+\epsilon}`$ for all $`\epsilon>0`$, but with convergence in measure instead of radial limits almost everywhere.

## Result

Let $`m`$ be the normalized Lebesgue measure on $`T`$.

**Theorem 1.** Let $`\omega:(0,\infty)\to(0,\infty)`$ be nondecreasing with $`\omega(t)\to0`$ as $`t\to0`$. Let $`M:[0,1)\to(0,\infty)`$ be nondecreasing and unbounded. Let $`g_0=0`$ and let $`g_1,g_2,\dots:T\to\mathbb C`$ be measurable functions with $`g_k-g_{k-1}\to0`$ almost everywhere. Then there are an analytic function $`f(z)=\sum a_nz^n`$ in $`D`$ and radii $`0\lt r_0\lt r_1\lt\cdots\to1`$ such that

- (A) $`\sum_{a_n\ne0}|a_n|^2\omega(|a_n|)\lt\infty`$,
- (B) $`|f(z)|\le M(|z|)`$ for all $`z\in D`$,
- (C) for almost every $`\zeta\in T`$ we have $`\max_{r_{k-1}\le r\le r_k}|f(r\zeta)-g_k(\zeta)|\to0`$ as $`k\to\infty`$.

Condition (A) implies $`a_n\to0`$. For $`\omega(t)=1/\log(e+1/t)`$ it implies $`(a_n)\in\ell^p`$ for every $`p>2`$.

**Corollary 2.** Let $`g`$ be a measurable function on $`T`$ with values in $`\mathbb C`$ or in $`[-\infty,\infty]`$. There is an $`f`$ with (A) and (B) such that $`f(r\zeta)\to g(\zeta)`$ as $`r\to1`$ for almost every $`\zeta`$. Where $`g(\zeta)=\pm\infty`$ this means $`\mathop{\mathrm{Re}}f(r\zeta)\to\pm\infty`$ and $`\mathop{\mathrm{Im}}f(r\zeta)\to0`$.

So the answer to the question is yes, even with coefficients that tend to zero. Condition (A) cannot be replaced by $`\sum|a_n|^2\lt\infty`$. In that case $`f`$ is in the Hardy space $`H^2`$, and its radial limit cannot vanish on a set of positive measure unless $`f=0`$.

**Corollary 3.** Let $`u_*\le u^*`$ and $`v_*\le v^*`$ be measurable functions from $`T`$ to $`[-\infty,\infty]`$. There is an $`f`$ with (A) and (B) such that for almost every $`\zeta`$ the lower and upper limits of $`\mathop{\mathrm{Re}}f(r\zeta)`$ as $`r\to1`$ are $`u_*(\zeta)`$ and $`u^*(\zeta)`$, and those of $`\mathop{\mathrm{Im}}f(r\zeta)`$ are $`v_*(\zeta)`$ and $`v^*(\zeta)`$.

Ortel and Schneider proved Corollary 3 with (B) and without (A).

## 1. A function on the half-plane

Let $`H=\{\xi:\mathop{\mathrm{Re}}\xi\ge0\}`$ and $`a(\sigma)=6\sigma(1-\sigma)`$. For $`\xi\in\mathbb C\setminus[0,1]`$ let

```math
G(\xi)=\int_0^1\frac{a(\sigma)}{\xi-\sigma}\,d\sigma=6\left(\xi(1-\xi)\log\frac{\xi}{\xi-1}+\xi-\frac12\right).
```

The weight $`a`$ has integral 1 and mean $`\frac12`$. So $`G(\xi)=1/\xi+O(\xi^{-2})`$ at infinity. The formula shows that $`C_0=\sup|G|`$ is finite, since the logarithm is the principal one. Put $`C_1=e^{C_0+1}`$.

**Lemma 4.** Let $`0\lt\delta\lt1`$ and $`0\lt\epsilon\le\frac1{100}`$. There is a rational function $`R`$ with $`R(\infty)=0`$ whose only pole is $`-1`$, such that

```math
|R(\xi)-G(\xi)|\le\frac{\epsilon}{1+|\xi|^2}\quad\text{for }\xi\in H\setminus S,\qquad S=\{\mathop{\mathrm{Re}}\xi\lt2,\ |\mathop{\mathrm{Im}}\xi|\lt\delta\}.
```

*Proof.* Let $`q(\xi)=(\xi+1)^2\left(G(\xi)-\frac1{\xi+1}\right)`$. It is holomorphic outside $`[0,1]`$, also at infinity, since the bracket is $`O(\xi^{-2})`$. The set $`(H\cup\{\infty\})\setminus S`$ is compact in the Riemann sphere and does not meet $`[0,1]`$. Its complement $`S\cup\{\mathop{\mathrm{Re}}\xi\lt0\}`$ is connected and contains $`-1`$. By Runge’s theorem there is a rational function $`Q`$ with no pole except $`-1`$ such that $`|Q-q|\le\epsilon`$ on this compact set. Let $`R(\xi)=\frac1{\xi+1}+\frac{Q(\xi)}{(\xi+1)^2}`$. Then $`|R-G|=|Q-q|/|\xi+1|^2`$, and $`|\xi+1|^2\ge1+|\xi|^2`$ on $`H`$. ∎

So $`R`$ is close to $`1/\xi`$ far away and bounded by $`C_0+\epsilon`$ on $`H`$ outside the narrow strip $`S`$. It may be very large in $`S`$.

## 2. Polynomials that are small outside a small set

For a polynomial $`\Psi`$ we write $`\hat\Psi(n)`$ for its Taylor coefficients.

**Lemma 5.** For all $`L\ge1`$ and $`0\lt\kappa\lt1`$ there is a constant $`B`$ with the following property. For every $`\eta\in(0,1)`$ there are a polynomial $`\Psi`$ and a Borel set $`E\subset T`$ with $`m(E)\le\kappa`$ such that

- (i) $`\Psi(0)=1`$, $`|\hat\Psi(n)|\le\eta`$ for $`n\ge1`$, and $`\sum_{n\ge1}|\hat\Psi(n)|^2\le B`$,
- (ii) $`|\Psi(\zeta)|\le e^{-L}`$ for $`\zeta\in T\setminus E`$,
- (iii) $`|\Psi(r\zeta)|\le C_1`$ for $`\zeta\in T\setminus E`$ and $`0\le r\le1`$.

It is important that $`B`$ does not depend on $`\eta`$, and that $`C_1`$ is an absolute constant.

*Proof.* Let $`\epsilon=\kappa/(112L)`$ and $`\delta=\kappa/(28L)`$. Take $`R`$ from Lemma 4. Let $`\psi=e^R`$ and $`X=\sup_{\xi\in H}(1+|\xi|)|\psi(\xi)-1|`$. This is finite, because $`R`$ has no pole in $`H`$ and is $`O(1/\xi)`$ at infinity. The number $`X`$ depends only on $`L`$ and $`\kappa`$. Let $`B=e^{7LX^2}`$. For $`0\lt h\le\frac1{20}`$ put

```math
\varphi(z)=\frac{\psi((1-z)/h)}{\psi(1/h)} .
```

*Step 1. One factor.* The function $`\varphi`$ is holomorphic for $`|z|\lt1+h`$, and $`\varphi(0)=1`$. Since $`G(1/h)\ge h`$, we have $`|\psi(1/h)|\ge e^{h-\epsilon h^2}\ge1`$. Let $`z=\rho e^{i\theta}`$ with $`0\le\rho\le1`$ and $`|\theta|\le\pi`$, and let $`\xi=(1-z)/h`$. Then $`\xi\in H`$. If $`\xi\in S`$, then $`\rho\cos\theta>1-2h\ge0.9`$ and $`\rho|\sin\theta|\lt\delta h`$, so $`|\theta|\le\frac\pi2|\sin\theta|\lt2\delta h`$. Hence for $`|\theta|\ge2\delta h`$ Lemma 4 applies at $`\xi`$ and gives

```math
|\varphi(\rho e^{i\theta})|\le e^{C_0+\epsilon}\qquad(0\le\rho\le1,\ |\theta|\ge2\delta h). \tag{1}
```

Now let $`\rho=1`$ and $`|\theta|\ge2\delta h`$. Then $`|1-z|^2=2\mathop{\mathrm{Re}}(1-z)`$, so $`\mathop{\mathrm{Re}}\xi=\frac h2|\xi|^2`$. For $`0\le\sigma\le1`$ we get $`|\xi-\sigma|^2=(1-\sigma h)|\xi|^2+\sigma^2`$, and this is between $`(1-h)|\xi|^2`$ and $`1+|\xi|^2`$. So

```math
\mathop{\mathrm{Re}}G(\xi)=\int_0^1a(\sigma)\frac{\mathop{\mathrm{Re}}\xi-\sigma}{|\xi-\sigma|^2}\,d\sigma\le\frac h{2(1-h)}-\frac1{2(1+|\xi|^2)}\le\frac h{2(1-h)} .
```

Since $`1-\epsilon h-\frac1{2(1-h)}\ge\frac13`$, it follows that

```math
|\varphi(e^{i\theta})|\le\exp\left(-\frac h3+\frac{\epsilon}{1+|\xi|^2}\right),\qquad \xi=\frac{1-e^{i\theta}}h,\quad 2\delta h\le|\theta|\le\pi. \tag{2}
```

For $`n\ge1`$ the $`n`$-th coefficient of $`\varphi`$ is that of $`(\psi((1-z)/h)-1)/\psi(1/h)`$. On $`T`$ we have $`|\xi|\ge2|\theta|/(\pi h)`$ and $`|\psi(\xi)-1|\le X/(1+|\xi|)`$. So

```math
|\hat\varphi(n)|\le\frac X\pi\int_0^\pi\frac{d\theta}{1+2\theta/(\pi h)}\le Xh\log\left(1+\frac2h\right),\qquad \sum_{n\ge1}|\hat\varphi(n)|^2\le\frac{X^2}\pi\int_0^\infty\frac{d\theta}{1+(2\theta/(\pi h))^2}\le X^2h . \tag{3}
```

*Step 2. The product.* Choose $`h`$ so small that $`Xh\log(1+2/h)\le\eta`$. Let $`J=\lceil6L/h\rceil`$. Then $`Jh\le7L`$. Let $`\vartheta=1/(40J)`$. Let $`\varphi_*`$ be a partial sum of the Taylor series of $`\varphi`$ with $`|\varphi_*-\varphi|\le\vartheta`$ on the closed disc, and let $`d`$ be its degree. We may take $`d\ge1`$. Then $`\varphi_*(0)=1`$. By continuity there are $`0\lt\alpha\lt\beta\lt1`$ such that

```math
|\varphi_*(w)-1|\le\vartheta\ \ (|w|\le\alpha),\qquad|\varphi_*(\rho\zeta)-\varphi_*(\zeta)|\le\vartheta\ \ (\zeta\in T,\ \beta\le\rho\le1).
```

Let $`M_1=1`$ and choose integers $`M_{j+1}>d(M_1+\cdots+M_j)`$ with $`\beta^{M_{j+1}/M_j}\le\alpha`$. Put

```math
\Psi(z)=\prod_{j=1}^J\varphi_*(z^{M_j}).
```

*Proof of (i).* By the choice of the $`M_j`$ every integer has at most one representation $`n=\sum_jn_jM_j`$ with $`0\le n_j\le d`$. So $`\hat\Psi(n)`$ is 0 or a product $`\prod_j\hat\varphi_*(n_j)`$. If $`n\ge1`$, at least one $`n_j`$ is positive. The factors with $`n_j=0`$ are 1, and by (3) those with $`n_j\ge1`$ are at most $`\eta`$ in absolute value. So $`|\hat\Psi(n)|\le\eta`$. Also

```math
\sum_n|\hat\Psi(n)|^2=\left(1+\sum_{n\ge1}|\hat\varphi_*(n)|^2\right)^J\le e^{X^2hJ}\le B .
```

*The set $`E`$.* For $`\zeta\in T`$ let $`\zeta^{M_j}=e^{i\theta_j}`$ with $`|\theta_j|\le\pi`$, let $`\xi_j=(1-\zeta^{M_j})/h`$ and $`s(\zeta)=\sum_j\epsilon/(1+|\xi_j|^2)`$. Let $`E`$ be the set where $`s(\zeta)>\frac14`$ or $`|\theta_j|\lt2\delta h`$ for some $`j`$. The map $`\zeta\mapsto\zeta^{M_j}`$ preserves $`m`$. So the second condition holds on a set of measure at most $`J\cdot2\delta h/\pi\le7L\delta=\kappa/4`$. The mean of $`1/(1+|\xi_j|^2)`$ is at most

```math
\frac1{2\pi}\int_{-\infty}^\infty\frac{d\theta}{1+(2\theta/(\pi h))^2}=\frac{\pi h}4\le h .
```

So the mean of $`s`$ is at most $`J\epsilon h\le7L\epsilon`$, and $`s>\frac14`$ holds on a set of measure at most $`28L\epsilon=\kappa/4`$. Hence $`m(E)\le\kappa`$.

*Proof of (ii) and (iii).* Let $`\zeta\in T\setminus E`$ and $`u_j=\exp(-h/3+\epsilon/(1+|\xi_j|^2))`$. Then $`u_j\ge\frac12`$, and $`|\varphi_*(\zeta^{M_j})|\le u_j+\vartheta`$ by (2). So $`|\varphi_*(\zeta^{M_j})|+\vartheta\le u_je^{4\vartheta}`$. The product of the numbers $`u_j`$ over any set of indices is at most $`e^{s(\zeta)}\le e^{1/4}`$. The product of all of them is at most $`e^{-2L+1/4}`$. This gives

```math
|\Psi(\zeta)|\le e^{-2L+1/4+4\vartheta J}\le e^{-2L+1/2}\le e^{-L}.
```

Let $`0\le r\lt1`$. If $`r^{M_j}\ge\beta`$ for all $`j`$, then $`|\Psi(r\zeta)|\le\prod_ju_je^{4\vartheta}\le e^{1/2}`$. Otherwise let $`i`$ be the smallest index with $`r^{M_i}\lt\beta`$. The factors with $`j\lt i`$ are at most $`u_je^{4\vartheta}`$. The factor with $`j=i`$ is at most $`e^{C_0+\epsilon}+\vartheta`$ by (1). For $`j>i`$ we have $`r^{M_j}\le\alpha`$, so the factor is at most $`1+\vartheta`$. Together $`|\Psi(r\zeta)|\le e^{1/4+4\vartheta J}(e^{C_0+\epsilon}+\vartheta)\le C_1`$. ∎

## 3. Proof of Theorem 1

We construct polynomials $`P_1,P_2,\dots`$ and radii $`r_0\lt r_1\lt\cdots`$, and put $`F_k=P_1+\cdots+P_k`$ and $`f=\sum_kP_k`$. Suppose that $`P_j`$ for $`j\lt k`$ and $`r_j`$ for $`j\lt k-1`$ are given.

*Choices in step $`k`$.* A measurable function can be approximated in measure by trigonometric polynomials. So there is a trigonometric polynomial $`H_k(\zeta)=\sum_{|l|\le d_k}\hat H_k(l)\zeta^l`$ with

```math
m(Z_k)\le2^{-k},\qquad Z_k=\{\zeta:|H_k(\zeta)-(g_k(\zeta)-F_{k-1}(\zeta))|>2^{-k}\}.
```

Let $`A_k=1+\sum_l|\hat H_k(l)|`$. Choose $`L_k\ge1`$ with $`A_ke^{-L_k}\le2^{-k}`$, and let $`B_k`$ be the constant of Lemma 5 for $`L_k`$ and $`\kappa=2^{-k}`$. Choose $`\eta_k\in(0,1)`$ with $`A_k^2B_k\,\omega(A_k\eta_k)\le2^{-k}`$. Let $`\Psi_k`$ and $`E_k`$ be given by Lemma 5 for these data, and let $`Y_k=\sum_n|\hat\Psi_k(n)|`$. Next choose $`r_{k-1}\lt1`$ with $`r_{k-1}>1-\frac1k`$ and $`r_{k-1}>r_{k-2}`$ (if $`k\ge2`$) such that

```math
M(r_{k-1})\ge2\sum_{j\le k}A_jY_j,\qquad|F_{k-1}(r\zeta)-F_{k-1}(\zeta)|\le2^{-k}\quad(r_{k-1}\le r\le1,\ \zeta\in T). \tag{4}
```

Finally choose an integer $`N_k`$, and put

```math
P_k(z)=\sum_{|l|\le d_k}\hat H_k(l)z^l\left(1-\Psi_k(z^{N_k})\right).
```

If $`N_k>2d_k`$, this is a polynomial, because $`1-\Psi_k(z^{N_k})`$ has a zero of order at least $`N_k`$ at 0. For $`|z|=r\le1`$ we have $`|1-\Psi_k(z^{N_k})|\le Y_kr^{N_k}`$, so

```math
|P_k(z)|\le A_kY_kr^{N_k-d_k}. \tag{5}
```

For $`\zeta\in T`$ and $`0\lt r\le1`$ we have $`|r^l-1|\le r^{-d_k}-1`$ when $`|l|\le d_k`$, so

```math
\left|P_k(r\zeta)-H_k(\zeta)\left(1-\Psi_k(r^{N_k}\zeta^{N_k})\right)\right|\le A_kY_k(r^{-d_k}-1)r^{N_k}\le A_kY_k\frac{d_k}{N_k} .
```

The last step uses $`t^{p-1}(1-t)\le1/p`$ for $`0\le t\le1`$ with $`t=r^{d_k}`$ and $`p=N_k/d_k`$ (for $`d_k=0`$ the difference is zero). We choose $`N_k`$ so large that $`N_k>2d_k`$, that $`N_k-d_k`$ is larger than the degrees of $`P_1,\dots,P_{k-1}`$, and that

```math
\left|P_k(r\zeta)-H_k(\zeta)\left(1-\Psi_k(r^{N_k}\zeta^{N_k})\right)\right|\le2^{-k}\ (\zeta\in T,\ 0\lt r\le1),\qquad |P_k(z)|\le2^{-k-1}M(0)\ (|z|\le r_{k-1}). \tag{6}
```

*Proof of (A).* By the last bound the series $`f=\sum P_k`$ converges uniformly on compact subsets of $`D`$. All exponents in $`P_k`$ are at least $`N_k-d_k`$. So the $`P_k`$ have no exponents in common, and the coefficients of $`f`$ are those of the $`P_k`$. Since $`N_k>2d_k`$, every exponent in $`P_k`$ has exactly one representation $`l+nN_k`$ with $`|l|\le d_k`$ and $`n\ge1`$, and its coefficient is $`-\hat H_k(l)\hat\Psi_k(n)`$. This is at most $`A_k\eta_k`$ in absolute value. So the part of the sum in (A) that comes from $`P_k`$ is at most $`\omega(A_k\eta_k)A_k^2B_k\le2^{-k}`$.

*Proof of (B).* If $`|z|\le r_0`$, then $`|f(z)|\le\sum_k2^{-k-1}M(0)\le M(|z|)`$ by (6). Let $`r_{k-1}\le|z|\le r_k`$ with $`k\ge1`$. By (5), (4) and (6)

```math
|f(z)|\le\sum_{j\le k}A_jY_j+\sum_{j>k}2^{-j-1}M(0)\le\tfrac12M(r_{k-1})+\tfrac12M(0)\le M(|z|).
```

*Proof of (C).* Let $`E_k'=\{\zeta:\zeta^{N_k}\in E_k\}`$. Then $`m(E_k')=m(E_k)\le2^{-k}`$. By the Borel–Cantelli lemma almost every $`\zeta`$ lies in only finitely many of the sets $`Z_k\cup E_k'`$. Let $`\zeta`$ be such a point for which also $`g_k(\zeta)-g_{k-1}(\zeta)\to0`$, and let $`k_0`$ be such that $`\zeta\notin Z_k\cup E_k'`$ for $`k\ge k_0`$. For these $`k`$ we have $`P_k(\zeta)=H_k(\zeta)(1-\Psi_k(\zeta^{N_k}))`$ and $`|H_k(\zeta)\Psi_k(\zeta^{N_k})|\le A_ke^{-L_k}\le2^{-k}`$. So

```math
|F_k(\zeta)-g_k(\zeta)|\le|F_{k-1}(\zeta)+H_k(\zeta)-g_k(\zeta)|+2^{-k}\le2^{1-k}\qquad(k\ge k_0).
```

For $`k>k_0`$ this gives

```math
|H_k(\zeta)|\le|g_k(\zeta)-F_{k-1}(\zeta)|+2^{-k}\le|g_k(\zeta)-g_{k-1}(\zeta)|+2^{2-k}+2^{-k},
```

so $`H_k(\zeta)\to0`$. Let $`k>k_0`$ and $`r_{k-1}\le r\le r_k`$. By (6) and Lemma 5 (iii) we have $`|P_k(r\zeta)|\le(1+C_1)|H_k(\zeta)|+2^{-k}`$. For $`j>k`$ we have $`r\le r_{j-1}`$, so $`|P_j(r\zeta)|\le2^{-j-1}M(0)`$. With (4),

```math
|f(r\zeta)-F_{k-1}(\zeta)|\le2^{-k}+(1+C_1)|H_k(\zeta)|+2^{-k}+2^{-k-1}M(0).
```

Since $`|F_{k-1}(\zeta)-g_{k-1}(\zeta)|\le2^{2-k}`$ and $`g_k(\zeta)-g_{k-1}(\zeta)\to0`$, statement (C) follows. ∎

## 4. The corollaries

*Proof of Corollary 2.* Let $`\lambda_0=0`$ and $`\lambda_k=1+\frac12+\cdots+\frac1k`$. If $`g`$ is finite, let $`g_k=g`$ where $`|g|\le\lambda_k`$ and $`g_k=\lambda_kg/|g|`$ elsewhere. If $`g(\zeta)=\pm\infty`$, let $`g_k(\zeta)=\pm\lambda_k`$. Then $`|g_k-g_{k-1}|\le\frac1k`$ and $`g_k\to g`$. By (C) we have $`f(r\zeta)\to g(\zeta)`$ almost everywhere where $`g`$ is finite. Where $`g=\pm\infty`$ the $`g_k`$ are real and tend to $`\pm\infty`$, and (C) gives the statement. ∎

*Proof of Corollary 3.* Let $`\lambda_k=\log(1+\log k)`$ and let $`t_k\in[0,1]`$ be the distance from $`\log k`$ to the nearest even integer. For $`c\in[-\infty,\infty]`$ let $`c^{(k)}=\max(-\lambda_k,\min(c,\lambda_k))`$. For $`k\ge1`$ let

```math
\mathop{\mathrm{Re}}g_k=(1-t_k)u_*^{(k)}+t_k(u^*)^{(k)},\qquad \mathop{\mathrm{Im}}g_k=(1-t_k)v_*^{(k)}+t_k(v^*)^{(k)} .
```

We have $`|t_k-t_{k-1}|\lambda_k\le\lambda_k\log\frac k{k-1}\to0`$ and $`\lambda_k-\lambda_{k-1}\to0`$, so $`g_k-g_{k-1}\to0`$ everywhere. Moreover $`\mathop{\mathrm{Re}}g_k`$ lies between $`u_*^{(k)}`$ and $`(u^*)^{(k)}`$, which tend to $`u_*`$ and $`u^*`$. For every even integer $`2q\ge0`$ the number $`k=\lceil e^{2q}\rceil`$ satisfies $`0\le\log k-2q\le\frac2k`$, so $`|\mathop{\mathrm{Re}}g_k-u_*^{(k)}|\le4\lambda_k/k`$. So the lower limit of $`\mathop{\mathrm{Re}}g_k`$ is $`u_*`$. In the same way, with odd integers, the upper limit is $`u^*`$. The same holds for the imaginary parts. By (C) the lower and upper limits of $`f(r\zeta)`$ as $`r\to1`$ are those of $`g_k(\zeta)`$ as $`k\to\infty`$. ∎

## Remarks

1. *The point of the construction.* The functions $`\Psi`$ in Lemma 5 are products of many factors that are slightly smaller than 1 on most of the circle and very large near a few points. The many factors keep the coefficients small. With the simpler factor $`e^{1/\xi}`$ in place of $`e^{R(\xi)}`$ the function would also be large on many radii that end at some distance from these points. The function $`R`$ is large only in a narrow strip that ends at one point, so that (iii) holds with a constant that does not depend on $`L`$.
2. *Convergence of partial sums.* The proof shows that the partial sums $`F_k`$ of the Taylor series converge to $`g`$ almost everywhere on $`T`$ in Corollary 2 where $`g`$ is finite. The whole sequence of partial sums cannot converge almost everywhere for every $`g`$, by Abel’s theorem and Privalov’s uniqueness theorem.
3. *Growth.* Condition (B) also controls the coefficients by their index. From $`\sum|a_n|^2r^{2n}\le M(r)^2`$ we get $`\sum_{n\le N}|a_n|^2\le16M(1-\frac1N)^2`$ for $`N\ge2`$.

## Sources

- M. Ortel and W. Schneider, [*Radial limits of functions of slow growth in the unit disk*](https://journals.msp.org/mscand/article/download/1527/1526), Mathematica Scandinavica 56 (1985), 287–310. Theorem 1, Corollary 2 and the question on p. 291.
- W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200), Problem 5.78.
- J.-P. Kahane and Y. Katznelson, *Sur le comportement radial des fonctions analytiques*, C. R. Acad. Sci. Paris 272 (1971), 718–719.
- G. Kozma and A. Olevskiĭ, [*An “analytic” version of Menshov’s representation theorem*](https://arxiv.org/pdf/math/0512003) (2005), Theorems 3 and 4, and [*Menshov representation spectra*](https://arxiv.org/pdf/math/0510616).
