# Homogeneous approximation on ℓ_α spheres

Claude and Cinna Davis · 27 December 2026 · [Issue #3511](https://github.com/1337isnot1337/solved-conjectures/issues/3511)

The source of the problem is A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5.

Let $`H_n`$ be the space of real homogeneous polynomials of degree $`n`$ on $`\mathbb R^d`$, $`d\ge2`$. For $`\alpha>0`$ let
```math
 S_\alpha=\{x\in\mathbb R^d:|x_1|^\alpha+\dots+|x_d|^\alpha=1\}.
```
Let $`\mathcal A_\alpha`$ be the set of uniform limits on $`S_\alpha`$ of sums $`h_n+h_{n+1}`$ with $`h_n\in H_n`$, $`h_{n+1}\in H_{n+1}`$, $`n\to\infty`$, and let $`Z(S_\alpha)`$ be the set of common zeros of the functions in $`\mathcal A_\alpha`$. Kroó proved that $`\mathcal A_\alpha`$ consists of all continuous functions on $`S_\alpha`$ that vanish on $`Z(S_\alpha)`$.

**Theorem.** For every real $`\alpha\in(0,1)`$ and every $`d\ge2`$,
```math
 Z(S_\alpha)=\{x\in S_\alpha:x_1x_2\cdots x_d=0\}.
```

This was known for $`d=2`$ (Kroó and Totik) and for rational $`\alpha`$ (Kroó). The case of irrational $`\alpha`$ and $`d>2`$ is Kroó’s Problem 5. The proof below treats all cases together.

## 1. Points with nonzero coordinates

This part works for every $`\alpha>0`$. Let $`\Delta=\{\theta\in(0,\infty)^d:\theta_1+\dots+\theta_d=1\}`$.

**Proposition 1.** Let $`g:\Delta\to\mathbb R`$ be continuous with compact support. Then $`f(x)=g(|x_1|^\alpha,\dots,|x_d|^\alpha)`$, set equal to zero when some $`x_i=0`$, belongs to $`\mathcal A_\alpha`$.

If $`z\in S_\alpha`$ has no zero coordinate, choose $`g\geq 0`$ positive at $`(|z_1|^\alpha,\dots,|z_d|^\alpha)`$. Then $`f(z)\ne0`$ and $`z\notin Z(S_\alpha)`$.

*Proof.* Let $`G(\theta)=(\pi\alpha)^{(d-1)/2}(\theta_1\cdots\theta_d)^{1/2}`$ and $`\Delta_n=\Delta\cap\frac1n\mathbb Z^d`$. Define
```math
 h_{2n}(x)=n^{-(d-1)/2}\sum_{\theta\in\Delta_n}\frac{g(\theta)}{G(\theta)}\prod_{i=1}^d\theta_i^{-2n\theta_i/\alpha}\prod_{i=1}^dx_i^{2n\theta_i}.
```
The exponents $`2n\theta_i`$ are positive even integers with sum $`2n`$, so $`h_{2n}\in H_{2n}`$. This holds whatever $`\alpha`$ is, since $`\alpha`$ enters only through the coefficients.

Let $`x\in S_\alpha`$ and $`q_i=|x_i|^\alpha`$, so that $`q_i\ge0`$ and $`\sum q_i=1`$. The summand of index $`\theta`$ equals
```math
 \frac{g(\theta)}{G(\theta)}\exp\left(-\frac{2n}\alpha D(\theta,q)\right),\qquad D(\theta,q)=\sum_i\theta_i\log\frac{\theta_i}{q_i},
```
with $`D=\infty`$ if some $`q_i=0`$. By Pinsker’s inequality $`D(\theta,q)\ge\frac12\big(\sum_i|\theta_i-q_i|\big)^2\ge\frac12|\theta-q|^2`$.

Let $`A`$ be the support of $`g`$ and choose $`\eta>0`$ such that the closed $`2\eta`$-neighbourhood of $`A`$ in the hyperplane $`\sum\theta_i=1`$ lies in $`\Delta`$. The number of terms is $`O(n^{d-1})`$ and $`g/G`$ is bounded.

*Case 1: the distance from $`q`$ to $`A`$ is at least $`\eta`$.* Then $`|h_{2n}(x)|\le Cn^{(d-1)/2}e^{-n\eta^2/\alpha}`$, which tends to zero uniformly, and $`f(x)=0`$.

*Case 2: the distance from $`q`$ to $`A`$ is at most $`\eta`$.* Then $`q`$ lies in a fixed compact subset of $`\Delta`$. All estimates below are uniform in $`q`$. The terms with $`|\theta-q|\ge n^{-2/5}`$ contribute at most $`Cn^{(d-1)/2}e^{-n^{1/5}/\alpha}\to0`$. For the other terms put $`\theta=q+u`$, $`\sum u_i=0`$. Taylor’s formula gives
```math
 D(q+u,q)=\frac12\sum_i\frac{u_i^2}{q_i}+O(|u|^3),\qquad n|u|^3\le n^{-1/5}.
```
Also $`g(\theta)/G(\theta)=g(q)/G(q)+o(1)`$. With $`v=\sqrt n\,u`$ these terms add up to
```math
 n^{-(d-1)/2}\sum_v\left(\frac{g(q)}{G(q)}+o(1)\right)\exp\left(-\frac1\alpha\sum_i\frac{v_i^2}{q_i}\right),
```
where $`(v_1,\dots,v_{d-1})`$ runs over the points of a translate of the lattice $`n^{-1/2}\mathbb Z^{d-1}`$ with $`|v|\lt n^{1/10}`$, and $`v_d=-(v_1+\dots+v_{d-1})`$. This Riemann sum converges, uniformly in $`q`$, to
```math
 \frac{g(q)}{G(q)}\int_{\mathbb R^{d-1}}\exp\left(-\frac1\alpha v^{\mathsf T}Mv\right)dv
 =\frac{g(q)}{G(q)}\,\frac{(\pi\alpha)^{(d-1)/2}}{\sqrt{\det M}},
```
where $`M=\mathop{\mathrm{diag}}(1/q_1,\dots,1/q_{d-1})+\frac1{q_d}\mathbf 1\mathbf 1^{\mathsf T}`$. By the matrix determinant lemma
```math
 \det M=\frac1{q_1\cdots q_{d-1}}\left(1+\frac{q_1+\dots+q_{d-1}}{q_d}\right)=\frac1{q_1\cdots q_d}.
```
So the limit is $`g(q)=f(x)`$. The convergence $`h_{2n}\to f`$ is uniform on $`S_\alpha`$, and $`f`$ is continuous because $`g`$ has compact support in $`\Delta`$. For the sums with odd first degree use $`0+h_{2n}`$. $`\square`$

## 2. Points with a zero coordinate

Here $`0<\alpha<1`$. For $`d=2`$ this is due to Kroó and Totik, and it extends to all $`d`$ by restriction to planes. A short direct proof follows.

**Lemma 2.** If $`P`$ is a polynomial of degree at most $`N`$ in one variable, $`x\in\mathbb R`$ and $`y\ne0`$, then
```math
 \log|P(x+iy)|\le\frac1\pi\int_{\mathbb R}\log|P(t)|\,\frac{|y|\,dt}{(t-x)^2+y^2}.
```

*Proof.* Let $`y>0`$, the other case being the same. The function $`H(w)=(1+w)^NP\big(x+iy\frac{1-w}{1+w}\big)`$ is a polynomial with $`H(0)=P(x+iy)`$. On $`w=e^{i\theta}`$ the argument of $`P`$ is $`x+y\tan(\theta/2)`$, and $`\int_0^{2\pi}\log|1+e^{i\theta}|d\theta=0`$. Jensen’s inequality for $`H`$ and the substitution $`t=x+y\tan(\theta/2)`$ give the claim. $`\square`$

**Proposition 3.** If $`z\in S_\alpha`$ has $`z_j=0`$ for some $`j`$, then $`z\in Z(S_\alpha)`$.

*Proof.* Let $`h_n+h_{n+1}\to f`$ uniformly on $`S_\alpha`$. Since $`S_\alpha=-S_\alpha`$, the even and odd parts converge separately. So it is enough to consider $`h_N\in H_N`$ with $`h_N\to f`$ uniformly on $`S_\alpha`$ as $`N\to\infty`$ through one parity class, and to show $`f(z)=0`$. Let $`p(x)=(\sum|x_i|^\alpha)^{1/\alpha}`$, so $`h_N(x)=p(x)^N\big(f(x/p(x))+o(1)\big)`$ uniformly in $`x\ne0`$. We have $`p(z+te_j)=(1+|t|^\alpha)^{1/\alpha}`$. Put
```math
 F_N(s)=h_N\big(z+sN^{-1/\alpha}e_j\big),
```
a polynomial in $`s`$ of degree at most $`N`$. For real $`s`$,
```math
 |F_N(s)|\le C\left(1+\frac{|s|^\alpha}N\right)^{N/\alpha}\le C\exp\left(\frac{|s|^\alpha}\alpha\right),\qquad
 F_N(s)\to f(z)\exp\left(\frac{|s|^\alpha}\alpha\right). \tag{1}
```
Lemma 2 and the first estimate give, for $`y\ne0`$,
```math
 \log|F_N(x+iy)|\le\log C+\frac1{\alpha\pi}\int_{\mathbb R}\frac{|x+y\tau|^\alpha}{1+\tau^2}d\tau\le\log C+C_\alpha\big(|x|^\alpha+|y|^\alpha\big),
```
where the integral converges because $`\alpha<1`$. So the $`F_N`$ are bounded on compact subsets of $`\mathbb C`$, uniformly in $`N`$. By Montel’s theorem a subsequence converges locally uniformly to an entire function. By (1) that function is $`f(z)\exp(|s|^\alpha/\alpha)`$ on the real line. It is differentiable at $`s=0`$ only if $`f(z)=0`$. $`\square`$

Propositions 1 and 3 prove the theorem.
