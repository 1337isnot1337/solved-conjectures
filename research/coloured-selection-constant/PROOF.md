# The coloured selection constant decays only exponentially in the dimension

## Statement

Let $`d\ge1`$ and $`D=d+1`$. For Borel probability measures $`\mu_1,\dots,\mu_D`$ on $`\mathbb R^d`$ let $`x_1,\dots,x_D`$ be independent points, where $`x_i`$ has the law $`\mu_i`$. Let $`p_d`$ be the largest number such that for all $`\mu_1,\dots,\mu_D`$ there is a point $`x\in\mathbb R^d`$ with

```math
\mathbb P\bigl(x\in\mathop{\mathrm{conv}}\{x_1,\dots,x_D\}\bigr)\ge p_d .
```

If $`\mu_i`$ is the uniform measure on a finite set $`X_i`$, this says that $`x`$ is in at least $`p_d|X_1|\cdots|X_D|`$ rainbow simplices, that is, simplices with one vertex in each $`X_i`$.

[Karasev](https://arxiv.org/abs/1012.5890) proved $`p_d\ge\frac1{(d+1)!}`$ and [Jiang](https://arxiv.org/abs/1405.2503) proved $`p_d\ge\frac{2d}{(d+1)(d+1)!}`$, both for absolutely continuous measures. In the other direction, the construction of [Bukh, Matoušek and Nivasch](https://arxiv.org/abs/0804.4464) with equal measures gives $`p_d\le\frac{(d+1)!}{(d+1)^{d+1}}\lt1`$. So it was known that $`\ln(1/p_d)`$ is at least $`(1-o(1))d`$ and at most $`(1+o(1))d\ln d`$.

**Theorem 1.** *For every $`d\ge1`$*

```math
p_d\ \ge\ 10.04^{-(d+1)}\left(\frac{(d+1)!}{(d+1)^{d+1}}\right)^{3/2}\ \ge\ 45^{-(d+1)} .
```

*Consequently $`\ln(1/p_d)=\Theta(d)`$.*

For equal measures an exponential bound was asked for by Bárány and Kalai ([Conjecture 7.5](https://arxiv.org/abs/2108.08804)). Norin [found](https://arxiv.org/abs/2611.26229) the exact constant $`\frac{(d+1)!}{(d+1)^{d+1}}`$ in that case, and Lopez and Soberón [gave](https://arxiv.org/abs/2612.22686) another proof of an exponential bound. Theorem 1 is about $`D`$ different measures.

*Idea.* We lift the points to $`\mathbb R^D`$ and use the linear position of Forster. Then we take a Gaussian random point $`q`$ and estimate the average probability that $`q`$ is in the cone of the $`D`$ random vectors. This cone can be extremely thin if the vectors point in similar directions. Lemma 3 and Lemma 4 show that this is too rare to matter.

## 1. Reduction to finite sets in general position

We first prove the bound of Theorem 1 for the uniform measures on pairwise disjoint sets $`X_1,\dots,X_D`$ of $`n`$ points each, such that any $`D`$ points of $`X_1\cup\dots\cup X_D`$ are affinely independent. Write $`\pi`$ for the bound.

*The general case follows.* Given $`\mu_1,\dots,\mu_D`$, there are for every $`n`$ sets $`X_i^{(n)}`$ as above whose uniform measures $`\mu_i^{(n)}`$ converge weakly to $`\mu_i`$ as $`n\to\infty`$. (Approximate $`\mu_i`$ by the uniform measure on a multiset of $`n`$ points and move the points slightly.) Let $`x^{(n)}`$ be a point for these sets. There is a ball $`B`$ with $`\sum_i\mu_i^{(n)}(\mathbb R^d\setminus B)\lt\pi`$ for all $`n`$, so $`x^{(n)}\in B`$. We pass to a subsequence with $`x^{(n)}\to x`$. For $`\varepsilon>0`$ let $`F_\varepsilon`$ be the closed set of all $`(x_1,\dots,x_D)`$ for which $`x`$ has distance at most $`\varepsilon`$ from $`\mathop{\mathrm{conv}}\{x_1,\dots,x_D\}`$. For large $`n`$ in the subsequence the measure $`\mu_1^{(n)}\times\dots\times\mu_D^{(n)}`$ gives at least $`\pi`$ to $`F_\varepsilon`$. The product measures converge weakly, so $`\mu_1\times\dots\times\mu_D`$ also gives at least $`\pi`$ to $`F_\varepsilon`$. Now let $`\varepsilon\to0`$. ∎

## 2. Position

For $`x\in\mathbb R^d`$ let $`\hat x=(1,x)\in\mathbb R^D`$. Any $`D`$ of the $`Dn`$ vectors $`\hat x`$ with $`x\in\bigcup X_i`$ are linearly independent. By a theorem of [Forster](https://doi.org/10.1016/S0022-0000(02)00019-3) (J. Comput. System Sci. 65 (2002), 612–625; stated as Lemma 2.3 in [these notes](https://www.cs.princeton.edu/courses/archive/spr08/cos598D/scribe7.pdf#page=5)) there is an invertible matrix $`T`$ such that the unit vectors $`T\hat x/|T\hat x|`$ satisfy

```math
\sum_{x\in X_1\cup\dots\cup X_D}\frac{(T\hat x)(T\hat x)^{\mathsf T}}{|T\hat x|^2}=nI .
```

Let $`x_i`$ be uniform on $`X_i`$ and independent, let $`u_i=T\hat x_i/|T\hat x_i|`$, and let $`M_i=\mathbb E\,u_iu_i^{\mathsf T}`$. Then

```math
M_i\succeq0,\qquad\mathop{\mathrm{tr}}M_i=1,\qquad M_1+\dots+M_D=I . \tag{1}
```

Let $`\Delta=|\det(u_1,\dots,u_D)|\in[0,1]`$.

**Lemma 2.** $`\mathbb E\,\Delta^2\ge D!/D^D`$.

*Proof.* For symmetric matrices $`A_1,\dots,A_D`$ let $`\mathcal D(A_1,\dots,A_D)`$ be the coefficient of $`t_1\cdots t_D`$ in $`\det(t_1A_1+\dots+t_DA_D)`$, the mixed discriminant. It is linear in each $`A_i`$. Since $`\det(\sum t_iu_iu_i^{\mathsf T})=t_1\cdots t_D\Delta^2`$ and the $`u_i`$ are independent, $`\mathbb E\,\Delta^2=\mathcal D(M_1,\dots,M_D)`$. Under the conditions (1) this is at least $`D!/D^D`$ by the theorem of [Gurvits](https://arxiv.org/abs/math/0406420) (Bapat's conjecture). ∎

## 3. Two lemmas on unit vectors

**Lemma 3.** *Let $`u_1,\dots,u_D\in\mathbb R^D`$ be unit vectors and $`K>0`$. There are a positive semidefinite matrix $`Z`$ with $`\mathop{\mathrm{tr}}Z\le D/K^2`$ and numbers $`w_1,\dots,w_D\in(0,1]`$ such that*

```math
\frac1{w_i}=\max(1,u_i^{\mathsf T}Zu_i)\quad(1\le i\le D),\qquad\sum_{i=1}^Dw_iu_iu_i^{\mathsf T}\preceq K^2I .
```

*Proof.* Let $`\psi(y)=-y`$ for $`0\le y\le1`$ and $`\psi(y)=-1-\ln y`$ for $`y\ge1`$. This function is continuously differentiable with $`\psi'(y)=-\min(1,1/y)`$. On the closed cone of positive semidefinite matrices consider

```math
g(Z)=K^2\mathop{\mathrm{tr}}Z+\sum_{i=1}^D\psi(u_i^{\mathsf T}Zu_i).
```

Since $`0\le u_i^{\mathsf T}Zu_i\le\mathop{\mathrm{tr}}Z`$ and $`\psi(y)\ge-1-\ln(1+y)`$, we have $`g(Z)\to\infty`$ as $`\mathop{\mathrm{tr}}Z\to\infty`$. So $`g`$ has a minimum at some $`Z`$. Put $`w_i=\min(1,1/u_i^{\mathsf T}Zu_i)`$. For every $`H\succeq0`$ the derivative of $`g(Z+tH)`$ at $`t=0`$ from the right is not negative, so

```math
K^2\mathop{\mathrm{tr}}H-\sum_iw_iu_i^{\mathsf T}Hu_i\ge0 .
```

With $`H=vv^{\mathsf T}`$ this gives $`\sum w_iu_iu_i^{\mathsf T}\preceq K^2I`$. The matrix $`(1+t)Z`$ is positive semidefinite for all $`t`$ near 0. So the derivative of $`g((1+t)Z)`$ at $`t=0`$ is zero, and $`K^2\mathop{\mathrm{tr}}Z=\sum_iw_iu_i^{\mathsf T}Zu_i=\sum_i\min(u_i^{\mathsf T}Zu_i,1)\le D`$. ∎

For $`s>0`$ and $`v`$ with the Gaussian law $`N(0,sI)`$ on $`\mathbb R^D`$ let

```math
\Psi_s(u_1,\dots,u_D)=\mathbb E_v\prod_{i=1}^D\bigl(1+(u_i\cdot v)^2\bigr).
```

**Lemma 4.** *Let $`u_1,\dots,u_D\in\mathbb R^D`$ be unit vectors, $`Z\succeq0`$ and $`s>0`$. Then, with Euler's constant $`\gamma`$,*

```math
\prod_{i=1}^D(1+u_i^{\mathsf T}Zu_i)\le(2e^\gamma)^D\,e^{\mathop{\mathrm{tr}}Z/(2s)}\,\Psi_s(u_1,\dots,u_D).
```

The point is that $`\Psi_s`$ does not depend on $`Z`$.

*Proof.* Let $`\xi`$ be a standard normal variable. We first show for $`y\ge0`$

```math
\mathbb E\ln(1+y\xi^2)\ge\ln(1+y)-\gamma-\ln2 . \tag{2}
```

Let $`h(y)=\ln(1+y)-\mathbb E\ln(1+y\xi^2)`$. The function $`a\mapsto a/(1+ya)`$ is concave on $`[0,\infty)`$ and $`\mathbb E\xi^2=1`$, so $`h'(y)=\frac1{1+y}-\mathbb E\frac{\xi^2}{1+y\xi^2}\ge0`$. So $`h(y)`$ is at most its limit for $`y\to\infty`$. The quotient $`(1+y)/(1+y\xi^2)`$ is between $`1`$ and $`1/\xi^2`$. So the limit is $`-\mathbb E\ln\xi^2=\gamma+\ln2`$ by dominated convergence. This proves (2).

Let $`Y=Z+sI`$, let $`\nu`$ be the law $`N(0,Y)`$ and $`\nu_0`$ the law $`N(0,sI)`$. By Jensen's inequality

```math
\ln\Psi_s=\ln\mathbb E_\nu\Bigl[\frac{d\nu_0}{d\nu}\prod_i(1+(u_i\cdot v)^2)\Bigr]\ge\sum_i\mathbb E_\nu\ln(1+(u_i\cdot v)^2)-\mathbb E_\nu\ln\frac{d\nu}{d\nu_0}.
```

The last term is the relative entropy

```math
\mathbb E_\nu\ln\frac{d\nu}{d\nu_0}=\tfrac12\Bigl(\tfrac1s\mathop{\mathrm{tr}}Y-D-\ln\det(\tfrac1sY)\Bigr)=\tfrac12\Bigl(\tfrac1s\mathop{\mathrm{tr}}Z-\ln\det(I+\tfrac1sZ)\Bigr)\le\frac{\mathop{\mathrm{tr}}Z}{2s}.
```

Under $`\nu`$ the variable $`u_i\cdot v`$ is normal with mean 0 and variance $`u_i^{\mathsf T}Yu_i\ge u_i^{\mathsf T}Zu_i`$. So (2) gives $`\mathbb E_\nu\ln(1+(u_i\cdot v)^2)\ge\ln(1+u_i^{\mathsf T}Zu_i)-\gamma-\ln2`$. The sum over $`i`$ gives the lemma. ∎

## 4. A Gaussian point

Let $`q`$ be a standard Gaussian vector in $`\mathbb R^D`$, independent of $`x_1,\dots,x_D`$, and let $`C(u)=\{\sum\lambda_iu_i:\lambda_i>0\}`$ for $`u=(u_1,\dots,u_D)`$.

**Lemma 5.** *For $`K,s>0`$ and all unit vectors $`u_1,\dots,u_D`$*

```math
\mathbb P_q(q\in C(u))\ge B^{-D}\,\Delta\,\Psi_s(u)^{-1/2},\qquad B=2K\,(2e^\gamma)^{1/2}\,e^{1/(4sK^2)} .
```

*Proof.* The number $`\Psi_s(u)`$ is finite and at least 1. If $`\Delta=0`$, there is nothing to prove, so let $`\Delta>0`$. Take $`Z`$ and $`w_i`$ from Lemma 3. We substitute first $`q=\sum\lambda_iu_i`$ and then $`\lambda_i=w_i^{1/2}t_i`$:

```math
\mathbb P_q(q\in C(u))=\frac{\Delta}{(2\pi)^{D/2}}\int_{(0,\infty)^D}e^{-|\sum\lambda_iu_i|^2/2}\,d\lambda=\frac{\Delta\prod w_i^{1/2}}{(2\pi)^{D/2}}\int_{(0,\infty)^D}e^{-|\sum t_iw_i^{1/2}u_i|^2/2}\,dt .
```

Let $`W`$ be the matrix with the columns $`w_i^{1/2}u_i`$. Then $`WW^{\mathsf T}=\sum w_iu_iu_i^{\mathsf T}\preceq K^2I`$, so $`|\sum t_iw_i^{1/2}u_i|=|Wt|\le K|t|`$. The last integral is therefore at least $`(\pi/2)^{D/2}K^{-D}`$, and

```math
\mathbb P_q(q\in C(u))\ge(2K)^{-D}\,\Delta\prod_iw_i^{1/2}.
```

By Lemma 3 and Lemma 4

```math
\prod_i\frac1{w_i}\le\prod_i(1+u_i^{\mathsf T}Zu_i)\le(2e^\gamma)^D\,e^{D/(2sK^2)}\,\Psi_s(u). \qquad ∎
```

## 5. Proof of Theorem 1

Now $`u_1,\dots,u_D`$ are the random vectors of Section 2, and $`0\lt s\lt\frac12`$. Since they are independent, (1) gives

```math
\mathbb E\,\Psi_s(u)=\mathbb E_v\prod_i(1+v^{\mathsf T}M_iv)\le\mathbb E_v\,e^{\sum_iv^{\mathsf T}M_iv}=\mathbb E_v\,e^{|v|^2}=(1-2s)^{-D/2}. \tag{3}
```

By Hölder's inequality with the exponents $`\frac32`$ and $`3`$,

```math
\mathbb E\,\Delta^{2/3}=\mathbb E\Bigl[\bigl(\Delta\Psi_s^{-1/2}\bigr)^{2/3}\Psi_s^{1/3}\Bigr]\le\bigl(\mathbb E\,\Delta\Psi_s^{-1/2}\bigr)^{2/3}\bigl(\mathbb E\,\Psi_s\bigr)^{1/3}.
```

Since $`0\le\Delta\le1`$, we have $`\Delta^{2/3}\ge\Delta^2`$. With Lemma 2 and (3)

```math
\mathbb E\,\Delta\Psi_s^{-1/2}\ge\Bigl(\frac{D!}{D^D}\Bigr)^{3/2}(1-2s)^{D/4}.
```

By Lemma 5

```math
\mathbb P(q\in C(u))\ge\Bigl(B\,(1-2s)^{-1/4}\Bigr)^{-D}\Bigl(\frac{D!}{D^D}\Bigr)^{3/2}.
```

Here the probability is over $`q`$ and $`u`$. We take $`s=\frac13`$ and $`K^2=\frac32`$. Then $`4sK^2=2`$ and

```math
B\,(1-2s)^{-1/4}=\sqrt6\,(2e^\gamma)^{1/2}\,e^{1/2}\,3^{1/4}\lt10.04 .
```

So there is a fixed vector $`q`$ for which the event $`q\in C(u)`$ has at least the probability

```math
\pi=10.04^{-D}\Bigl(\frac{D!}{D^D}\Bigr)^{3/2}\ge(10.04\,e^{3/2})^{-D}\ge45^{-D}
```

with respect to $`x_1,\dots,x_D`$. If $`q\in C(u)`$, then $`T^{-1}q`$ is a combination of $`\hat x_1,\dots,\hat x_D`$ with positive coefficients. Its first coordinate $`c`$ is the sum of these coefficients. So $`c>0`$, and $`T^{-1}q=c\,(1,x)`$, where $`x\in\mathop{\mathrm{conv}}\{x_1,\dots,x_D\}`$. The point $`x`$ depends only on $`q`$. This proves the lower bound.

*The upper bound.* For every $`\varepsilon>0`$ and all large $`n`$ there is by [Bukh, Matoušek and Nivasch](https://arxiv.org/abs/0804.4464) (Theorem 1.3) a set $`S`$ of $`n`$ points in general position in $`\mathbb R^d`$ such that no point is in more than $`(\frac{D!}{D^D}+\varepsilon)\binom nD`$ of the simplices of $`S`$. Let all $`\mu_i`$ be uniform on $`S`$. The points $`x_1,\dots,x_D`$ are different with probability $`1-O_d(1/n)`$, and then their set is a uniform random $`D`$-subset of $`S`$. So $`p_d\le D!/D^D=e^{-(1+o(1))d}`$. ∎

## Remarks

1. *Closed and open simplices.* In the case of finite sets in general position the proof gives a point in the interior of the simplices that are counted.
2. *What stays open.* We do not know whether $`p_d=\frac{(d+1)!}{(d+1)^{d+1}}`$. This holds for $`d=1`$ and $`d=2`$, where Jiang's bound is $`\frac12`$ and $`\frac29`$.
