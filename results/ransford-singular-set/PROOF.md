# Power series that are bounded on their singular set

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

**Prior work (noted 27 December 2026).** Yiyuan Wang, Ao Xiao and Fangfang Zhou posted a [complete proof](https://hexagonmath.org/abs/2612.08320v1) of the same theorem on 26 December 2026, one day before this one. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ransford-singular-set/REVIEW.md#earlier-work) compares the two proofs.

Let $`\mathbb T`$ be the unit circle, $`m`$ its normalized Lebesgue measure, and $`S_N(\xi)=\sum_{n=0}^Na_n\xi^n`$.

**Theorem.** Let $`f(z)=\sum_{n\ge0}a_nz^n`$ converge for $`|z|<1`$, and let $`E\subset\mathbb T`$ be a nonempty closed set such that $`f`$ extends analytically across every point of $`\mathbb T\setminus E`$. Suppose that $`\sup_N|S_N(\xi)|<\infty`$ for every $`\xi\in E`$. Then $`a_n\to0`$. Consequently $`\sum a_n\xi^n=f(\xi)`$ for every $`\xi\in\mathbb T\setminus E`$, uniformly on compact subsets of $`\mathbb T\setminus E`$.

There is no condition on the measure of $`E`$, and the bound may depend on $`\xi`$. If the radius of convergence is 1, the singular set is closed and nonempty, so the theorem answers [Problem 5.72 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=112), where the bound is uniform on $`E`$. The answer is yes.

## Notation

For $`h\in C^\infty(\mathbb T)`$ let $`\hat h(n)=\int h(\xi)\xi^{-n}\,dm(\xi)`$, and let $`h',h''`$ be the derivatives in the angle. For a bounded sequence $`c=(c_n)_{n\in\mathbb Z}`$ put

```math
\langle c,h\rangle=\sum_{n\in\mathbb Z}c_n\hat h(-n).
```

This is the value of the distribution $`\sum c_n\xi^n`$ at $`h`$. Put $`a_n=0`$ for $`n<0`$. For $`\xi\in E`$ we have $`|a_n|=|S_n(\xi)-S_{n-1}(\xi)|`$, so $`(a_n)`$ is bounded. For $`h\in C^\infty(\mathbb T)`$,

```math
\langle a,\xi^{-n}h\rangle=\sum_{m\in\mathbb Z}a_{n+m}\hat h(-m). \tag{1}
```

$`K`$ denotes absolute constants that may change from line to line.

## 1. Two lemmas

**Lemma 1.** Let $`F\subset\mathbb T`$ be closed and nonempty, and $`O=\mathbb T\setminus F`$. There are functions $`\chi_i\in C_c^\infty(O)`$, $`0\le\chi_i\le1`$, numbers $`0\lt r_i\le2\pi`$ and points $`y_i\in F`$, for $`i`$ in a countable set, such that

* $`\sum_i\chi_i=1`$ on $`O`$ and $`\sum_ir_i\lt\infty`$,
* $`|x-y_i|\le r_i`$ for $`x\in\mathop{\mathrm{supp}}\chi_i`$, and $`m(\mathop{\mathrm{supp}}\chi_i)\le r_i`$,
* $`|\chi_i'|\le Kr_i^{-1}`$ and $`|\chi_i''|\le Kr_i^{-2}`$.

*Proof.* The components of $`O`$ are open arcs $`\{e^{i(\alpha+t)}:0\lt t\lt L\}`$ whose endpoints $`e^{i\alpha},e^{i(\alpha+L)}`$ are in $`F`$, and their lengths have sum at most $`2\pi`$. (The endpoints coincide if $`F`$ is a single point.) Take one component. Let $`\eta\in C^\infty(\mathbb R)`$ be nondecreasing with $`\eta(t)=0`$ for $`t\le1`$ and $`\eta(t)=1`$ for $`t\ge2`$. Use the functions

```math
\eta\Bigl(\frac{4t}L\Bigr)\,\eta\Bigl(\frac{4(L-t)}L\Bigr),\qquad \lambda_j(t)=\eta\Bigl(\frac{2^{j+2}t}L\Bigr)-\eta\Bigl(\frac{2^{j+1}t}L\Bigr),\qquad \lambda_j(L-t)\qquad(j\ge1).
```

For $`0\lt t\lt L`$ we have $`\sum_{j\ge1}\lambda_j(t)=1-\eta(4t/L)`$. This vanishes for $`t\ge L/2`$, and $`\sum_{j\ge1}\lambda_j(L-t)=1-\eta(4(L-t)/L)`$ vanishes for $`t\le L/2`$. Since $`uv+(1-u)+(1-v)=1+(1-u)(1-v)`$, all the functions together have sum 1. The first function is supported in $`[L/4,3L/4]`$. Give it $`r=L`$ and either endpoint. The function $`\lambda_j`$ is supported in $`[2^{-j-2}L,2^{-j}L]`$. Give it $`r=2^{-j}L`$ and the endpoint $`e^{i\alpha}`$. Treat $`\lambda_j(L-t)`$ in the same way with the other endpoint. The bounds for the derivatives hold with a constant that depends only on $`\eta`$. The numbers $`r`$ of one component have sum $`3L`$. ∎

**Lemma 2.** Let $`0\lt r\le2\pi`$ and $`y\in\mathbb T`$. Let $`\psi\in C^2(\mathbb T)`$ satisfy $`|x-y|\le r`$ on $`\mathop{\mathrm{supp}}\psi`$, $`m(\mathop{\mathrm{supp}}\psi)\le r`$ and $`|\psi|\le D`$, $`|\psi'|\le Dr^{-1}`$, $`|\psi''|\le Dr^{-2}`$. Let $`c_p,\dots,c_q`$ be complex numbers with $`\bigl|\sum_{n=p}^sc_ny^n\bigr|\le M`$ for $`p\le s\le q`$. Then

```math
\Bigl|\int\psi(x)\sum_{n=p}^qc_nx^n\,dm(x)\Bigr|\le KDMr .
```

*Proof.* Let $`\theta(n)=\int\psi(x)(x/y)^n\,dm(x)`$. The integral in the lemma is $`\sum_{n=p}^qc_ny^n\theta(n)`$. Summation by parts bounds it by

```math
M\Bigl(|\theta(q)|+\sum_{n\in\mathbb Z}|\theta(n)-\theta(n+1)|\Bigr),\qquad \theta(n)-\theta(n+1)=\int\psi(x)\Bigl(1-\frac xy\Bigr)\Bigl(\frac xy\Bigr)^n\,dm(x).
```

Here $`|\theta(q)|\le Dr`$. The function $`\psi(x)(1-x/y)`$ is at most $`Dr`$ in modulus, and its second derivative is at most $`Dr^{-1}+2Dr^{-1}+D\le KDr^{-1}`$. Two integrations by parts give $`|\theta(n)-\theta(n+1)|\le KD\min(r^2,n^{-2})`$. The sum over $`n`$ is at most $`KDr`$. ∎

So one point $`y`$ at which the partial sums are bounded controls the integral over a neighbouring arc whose length is comparable to the distance from $`y`$.

## 2. Reduction to one arc

Call an open set $`V\subset\mathbb T`$ *good* if $`\langle a,\xi^{-n}\varphi\rangle\to0`$ as $`n\to\infty`$ for every $`\varphi\in C_c^\infty(V)`$.

If $`f`$ extends analytically across every point of an open arc $`V`$, then $`V`$ is good. Indeed, for $`\varphi\in C_c^\infty(V)`$,

```math
\langle a,\xi^{-n}\varphi\rangle=\lim_{\rho\to1^-}\int f(\rho\xi)\xi^{-n}\varphi(\xi)\,dm(\xi)=\int f(\xi)\varphi(\xi)\xi^{-n}\,dm(\xi),
```

and this tends to 0 by the Riemann–Lebesgue lemma. By partitions of unity, a union of good sets is good. Let $`U`$ be the largest good set, and $`F=\mathbb T\setminus U`$. Then $`F`$ is closed and $`F\subset E`$.

If $`F=\emptyset`$, then $`\varphi=1`$ gives $`a_n=\langle a,\xi^{-n}\rangle\to0`$, as claimed. *Suppose from now on that* $`F\ne\emptyset`$. We derive a contradiction.

The closed sets $`\{\xi\in F:|S_N(\xi)|\le C\text{ for all }N\}`$, $`C=1,2,\dots`$, cover $`F`$. By Baire’s theorem there are an open arc $`V`$ (or $`V=\mathbb T`$) and a number $`C`$ such that $`A=F\cap V`$ is not empty and

```math
|S_N(\xi)|\le C\qquad(\xi\in A,\ N\ge0). \tag{2}
```

We show that $`V`$ is good. Then $`V\subset U`$, which contradicts $`A\ne\emptyset`$.

Assume that $`V`$ is not good. Then there are $`\varphi\in C_c^\infty(V)`$, a number $`\delta>0`$ and $`n_1\lt n_2\lt\cdots`$ with $`|\langle a,\xi^{-n_k}\varphi\rangle|\ge\delta`$ for all $`k`$. After passing to a subsequence, $`a_{n_k+m}\to b_m`$ as $`k\to\infty`$ for every $`m\in\mathbb Z`$. The sequence $`b=(b_m)`$ is bounded. By (1) and dominated convergence, $`\langle a,\xi^{-n_k}h\rangle\to\langle b,h\rangle`$ for every $`h\in C^\infty(\mathbb T)`$. Hence

```math
\langle b,\varphi\rangle\ne0,\qquad \langle b,h\rangle=0\quad\text{for } h\in C_c^\infty(U). \tag{3}
```

For $`p\le q`$ let

```math
P^{(k)}_{p,q}(x)=\sum_{m=p}^qa_{n_k+m}x^m,\qquad Q_{p,q}(x)=\sum_{m=p}^qb_mx^m .
```

By (2), $`|P^{(k)}_{p,q}|\le2C`$ on $`A`$, because $`x^{n_k}P^{(k)}_{p,q}(x)`$ is a difference of two partial sums (or one partial sum, or 0). Letting $`k\to\infty`$ gives $`|Q_{p,q}|\le2C`$ on $`A`$.

## 3. Integrals over the complement vanish in the limit

**Lemma 3.** Let $`h\in C^\infty(\mathbb T)`$. Let $`P_j=Q_{p_j,q_j}`$ with $`p_j\to-\infty`$, $`q_j\to\infty`$, or $`P_j=P^{(k_j)}_{p_j,q_j}`$ with in addition $`k_j\to\infty`$. Then

```math
\int_A\varphi hP_j\,dm\to\langle b,\varphi h\rangle .
```

*Proof.* We have $`\int_{\mathbb T}\varphi hP_j\,dm=\sum_{m=p_j}^{q_j}c^{(j)}_m\widehat{\varphi h}(-m)`$, where $`c^{(j)}_m`$ is $`b_m`$ or $`a_{n_{k_j}+m}`$. By dominated convergence this tends to $`\langle b,\varphi h\rangle`$. Since $`\varphi`$ vanishes off $`V`$, it remains to show that $`\int_{U}\varphi hP_j\,dm\to0`$. This is trivial if $`U=\emptyset`$. Otherwise take $`\chi_i,r_i,y_i`$ from Lemma 1 for the set $`F`$. As $`P_j`$ is bounded for each fixed $`j`$,

```math
\int_{U}\varphi hP_j\,dm=\sum_i\int\chi_i\varphi hP_j\,dm. \tag{4}
```

For fixed $`i`$ the function $`\chi_i\varphi h`$ is in $`C_c^\infty(U)`$. By dominated convergence and (3), the $`i`$-th term tends to $`\langle b,\chi_i\varphi h\rangle=0`$ as $`j\to\infty`$.

It remains to bound the terms uniformly in $`j`$. Let $`d>0`$ be the distance from $`\mathop{\mathrm{supp}}\varphi`$ to $`\mathbb T\setminus V`$ (any $`d>0`$ if $`V=\mathbb T`$). Consider an $`i`$ with $`r_i\lt d`$ and $`\mathop{\mathrm{supp}}\chi_i\cap\mathop{\mathrm{supp}}\varphi\ne\emptyset`$. Then $`y_i\in V`$, so $`y_i\in A`$. All the sums $`\sum_{m=p_j}^sc^{(j)}_my_i^m`$ are at most $`2C`$ in modulus. The function $`\psi=\chi_i\varphi h`$ satisfies the hypotheses of Lemma 2 with $`y=y_i`$, $`r=r_i`$ and a number $`D`$ that depends only on $`\varphi`$ and $`h`$. So the $`i`$-th term of (4) is at most $`2KCD\,r_i`$ for every $`j`$. As $`\sum r_i\lt\infty`$, only finitely many $`i`$ have $`r_i\ge d`$. So the series (4) converges uniformly in $`j`$, and its sum tends to 0. ∎

## 4. The limit has a bounded density on the arc

The functions $`Q_{-j,j}`$ are bounded by $`2C`$ on $`A`$. A subsequence converges weak-* in $`L^\infty(A)`$ to some $`g`$ with $`|g|\le2C`$. Lemma 3 gives

```math
\langle b,\varphi h\rangle=\int_A\varphi gh\,dm\qquad(h\in C^\infty(\mathbb T)). \tag{5}
```

Let $`G=\varphi g`$ on $`A`$ and $`G=0`$ elsewhere. With $`h=1`$, (3) and (5) show that $`G`$ is not zero almost everywhere. Hence

```math
\kappa=\int|G|^2\,dm>0 .
```

In particular, if $`m(E)=0`$, this is already the contradiction.

## 5. Orthogonality on the singular set

Define $`G_k\in L^2(A)`$ by $`G_k(x)=x^{n_k}\,\overline{\varphi(x)}\,G(x)`$.

**Lemma 4.** For every $`\varepsilon>0`$ there are $`k_0`$ and $`l_0`$ such that

```math
\Bigl|\int_AS_N\overline{G_k}\,dm-\kappa\Bigr|\le\varepsilon\qquad(k\ge k_0,\ N\ge n_k+l_0).
```

*Proof.* Put $`P=P^{(k)}_{-n_k,\,N-n_k}`$. Then $`S_N(x)=x^{n_k}P(x)`$, so $`S_N\overline{G_k}=\varphi P\,\overline G`$ on $`A`$, and $`|P|\le C`$ there. Let $`h`$ be a trigonometric polynomial with $`\|\overline G-h\|_{L^2(\mathbb T)}\le\varepsilon'`$. Then

```math
\Bigl|\int_A\varphi P\,\overline G\,dm-\int_A\varphi Ph\,dm\Bigr|\le C\|\varphi\|_\infty\varepsilon' .
```

By Lemma 3 and (5), $`\int_A\varphi Ph\,dm`$ tends to $`\int Gh\,dm`$ as $`k\to\infty`$ and $`N-n_k\to\infty`$. Finally $`|\int Gh\,dm-\kappa|\le\|G\|_{L^2}\varepsilon'`$. Choose $`\varepsilon'`$ small. ∎

Let $`B=\|\varphi G\|_{L^2}`$. Then $`\|G_k\|_{L^2(A)}=B`$, and

```math
\int_AG_k\overline{G_l}\,dm=\int|\varphi G|^2x^{n_k-n_l}\,dm\to0\qquad(|n_k-n_l|\to\infty)
```

by the Riemann–Lebesgue lemma. Let $`R`$ be a positive integer. Choose $`k_1\lt\dots\lt k_R`$, all at least the $`k_0`$ of Lemma 4 for $`\varepsilon=\kappa/2`$, such that $`\bigl|\int_AG_{k_i}\overline{G_{k_j}}\,dm\bigr|\le B^2/R`$ for $`i\ne j`$. Then choose $`N\ge n_{k_R}+l_0`$. Lemma 4, the Cauchy–Schwarz inequality and (2) give

```math
\frac{R\kappa}2\le\Bigl|\int_AS_N\sum_{i=1}^R\overline{G_{k_i}}\,dm\Bigr|\le C\Bigl\|\sum_{i=1}^RG_{k_i}\Bigr\|_{L^2(A)}\le C\bigl(RB^2+RB^2\bigr)^{1/2}=CB\sqrt{2R} .
```

This is false for large $`R`$. The contradiction shows that $`V`$ is good, and so $`a_n\to0`$.

## 6. Convergence outside the singular set

It is a theorem of M. Riesz that $`a_n\to0`$ implies convergence at every point across which $`f`$ extends analytically, uniformly on compact sets of such points. Here is a proof. Let $`\xi_0=e^{it_0}`$ be such a point. Choose $`\tau>0`$ and $`R>1`$ such that $`f`$ is analytic in a neighbourhood of

```math
\Omega=\{\rho e^{it}:\tfrac12\le\rho\le R,\ |t-t_0|\le2\tau\}.
```

Let $`\zeta_\pm=e^{i(t_0\pm2\tau)}`$ and $`H_N(z)=(f(z)-S_N(z))\,z^{-N-1}(z-\zeta_+)^2(z-\zeta_-)^2`$. Let $`M=\sup|a_n|`$ and $`\varepsilon_N=\sup_{n\ge N}|a_n|`$. For $`|z|=\rho\lt1`$ we have $`|f-S_N||z|^{-N-1}\le\varepsilon_N/(1-\rho)`$. For $`|z|=\rho>1`$,

```math
|S_N(z)||z|^{-N-1}\le\sum_{j=1}^{N+1}|a_{N+1-j}|\rho^{-j}\le\frac{\varepsilon_{\lfloor N/2\rfloor}+M\rho^{-N/2}}{\rho-1},\qquad |f(z)||z|^{-N-1}\le\rho^{-N}\max_\Omega|f| .
```

On the two radial sides of $`\Omega`$ one of the factors $`|z-\zeta_\pm|^2`$ equals $`(1-\rho)^2`$. Since $`(\rho-1)\rho^{-N/2}\to0`$ uniformly for $`1\le\rho\le R`$, $`H_N\to0`$ uniformly on these sides. The same holds on the arcs $`\rho=\frac12`$ and $`\rho=R`$. By the maximum principle $`H_N\to0`$ uniformly on $`\Omega`$. On the arc $`|z|=1`$, $`|t-t_0|\le\tau`$ the factors $`z-\zeta_\pm`$ are bounded away from 0, so $`S_N\to f`$ uniformly there. ∎

## 7. Remarks

**Weaker hypothesis on the complement.** Analyticity on $`\mathbb T\setminus E`$ was used in Sections 1 to 5 only to show that $`\mathbb T\setminus E`$ is good. So $`a_n\to0`$ also holds if $`f`$ has *local pseudofunction boundary behaviour* on $`\mathbb T\setminus E`$, which is what “good” means. For sets $`E`$ of measure zero this is [Theorem 6.4 of Debruyne and Vindas](https://arxiv.org/abs/1604.05069).

**Values in a Banach space.** The theorem fails for functions with values in $`c_0`$. Let $`\psi\in C^\infty(\mathbb T)`$ have $`\int\psi\,dm\ne0`$ and vanish outside a closed arc $`I\ne\mathbb T`$. Let $`a_n=(\hat\psi(n-k))_{k\ge0}\in c_0`$. Then $`\|a_n\|\ge|\hat\psi(0)|`$ for all $`n`$, and the partial sums are bounded by $`\sum_m|\hat\psi(m)|`$ at every point of $`\mathbb T`$. The $`k`$-th coordinate of $`f`$ is $`\sum_{n\ge0}\hat\psi(n-k)z^n`$ for $`|z|\lt1`$. It extends analytically to the complement of $`I`$ by $`-\sum_{n<0}\hat\psi(n-k)z^n`$ for $`|z|>1`$, because the two boundary functions differ by $`\xi^k\psi(\xi)`$. The coordinates are bounded by $`\sum_m|\hat\psi(m)|`$ and tend to 0 locally uniformly off $`I`$ as $`k\to\infty`$, so $`f`$ is an analytic $`c_0`$-valued function off $`I`$. But the terms of its power series do not tend to 0 at any point of $`\mathbb T`$. The step that fails is the inequality in Section 5, which needs the inner product.
