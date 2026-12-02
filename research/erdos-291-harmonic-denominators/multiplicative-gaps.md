# Multiplicative gaps in the indices having a full harmonic denominator

**Published after independent review.** [Final proof and review](https://github.com/1337isnot1337/solved-conjectures/tree/98d4b35951270acd4a79a86607b7d5253ac241a5/results/shiu-harmonic-denominators) Write $H_n=u_n/d_n$ in lowest terms, $L_n=\mathop{\mathrm{lcm}}(1,\ldots,n)$, and $`G(x)=\#\{n\le x:d_n=L_n\}`$. Peter Shiu conjectured the existence of positive constants $c,C$ for which $c x/\log x\lt G(x)\lt Cx/\log x$ for all $x>1$. The following argument contradicts this pair of bounds even if required only eventually. It leaves open the original question of Erdős and Graham whether $G(x)$ is unbounded. [Shiu, revised version, page 2, Conjecture](https://arxiv.org/pdf/1607.02863#page=2) · [Erdős and Graham, printed page 34](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30)

**Gap theorem.** For every integer $`K\ge3`$, there are arbitrarily large real $`R`$ such that each integer $`n\in[2R,KR]`$ has $`d_n\lt L_n`$.

**Prime witnesses.** If $`p\mid u_k`$, $`m\ge1`$ and $`kp^m\le n\lt(k+1)p^m`$, the terms of $`p^mH_n`$ indexed by multiples of $`p^m`$ sum to $`H_k`$. The other terms belong to $`p\mathbb Z_{(p)}`$, the rationals of valuation at least one. Hence $`v_p(p^mH_n)\ge1`$ and $`p^m\nmid d_n`$, whereas $`p^m\mid L_n`$. For each $`2\le k\lt K`$ choose a prime divisor $`p_k`$ of $`u_k`$, possible since $`H_k>1`$. Let $`P`$ be the finite set of the chosen primes. For any odd prime $`s`$, the same lemma works with $`k=s-1`$, since pairing $`j`$ and $`s-j`$ shows $`H_{s-1}\equiv0\pmod s`$.

**Availability of fresh independent frequencies.** Set $`\lambda_p=1/\log p`$. Every finite-dimensional rational subspace $`U\subset\mathbb R`$ contains only finitely many $`\lambda_p`$. Here are the details of the transcendence input. Write $`r=\dim_{\mathbb Q}U\ge1`$, and choose a rational basis $`\alpha_1,\ldots,\alpha_r`$. For a prime with $`\lambda_p\in U`$, write $`\lambda_p=\sum_i a_{pi}\alpha_i`$ with $`a_{pi}\in\mathbb Q`$. Put $`x_p=(a_{pi}\log p)_{i=1}^r`$. Its coordinates belong to the space $`\mathcal L`$ of logarithms of nonzero algebraic numbers and its scalar product with $`\alpha`$ is one. Fix one of the primes $`p_0`$. The vectors $`x_p-x_{p_0}`$ for $`p\ne p_0`$ lie in $`V\cap\mathcal L^r`$, where $`V`$ is the complex linear hyperplane of vectors whose scalar product with $`\alpha`$ is zero. It meets $`\mathbb Q^r`$ only at zero. Waldschmidt’s Theorem 13.1, with zero additive coordinates, $`r`$ multiplicative coordinates and auxiliary subspace zero, gives $`\dim_{\mathbb Q}(V\cap\mathcal L^r)\le r(r-1)`$. These differences are rationally independent. In each coordinate of a relation, uniqueness of prime factorization makes the coefficient of each $`\log p`$ zero. Since some $`a_{pi}`$ is nonzero for each $`p`$, its coefficient in the original relation vanishes. Thus at most $`r(r-1)+1`$ prime frequencies belong to $`U`$. Dimension zero is immediate. [Waldschmidt, *Linear independence of logarithms of algebraic numbers*, Chapter 13, Theorem 13.1](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=110)

**Covering the boundaries.** For each integer $`j=2,\ldots,K`$, choose an odd prime $`s_j`$ whose frequency is outside the rational span of the frequencies of $`P`$ and of all previously chosen $`s_i`$. Use the preceding lemma inductively. Set $`w_j=s_j-1/2`$, strictly between $`s_j-1`$ and $`s_j`$. We can simultaneously achieve the following approximations at arbitrarily large $`t`$, to any fixed positive accuracy:

- $`t`$ is close to a multiple of $`\log p`$ for every $`p\in P`$.
- $`t+\log j`$ is close to $`\log w_j`$ modulo $`\log s_j`$ for every $`j`$.

Indeed the closure of the continuous phase flow $`t\mapsto(t\lambda_p)_p`$ modulo one on all these coordinates is the product of its closure on $`P`$ with the full torus on the $`s_j`$. Every integer character vanishing on the combined flow gives a rational relation among the frequencies, which has zero coefficients on the new coordinates by construction. The character criterion for torus subgroups gives the product assertion. Equidistribution on the closure follows by averaging each character over $`[0,T]`$, so every nonempty relatively open neighborhood of the prescribed point is visited at arbitrarily large positive times.

Here is the order in which to fix the tolerances. Put $`R=e^t`$. For each $`j`$ choose $`\delta_j>0`$ small enough that
```math
s_j-1\lt w_j e^{-2\delta_j}\lt w_j e^{2\delta_j}\lt s_j .
```
Choose $`0<\eta<1/4`$ so that $`|\log(x/j)|\lt\delta_j`$ whenever $`|x-j|\le\eta`$, simultaneously for $`2\le j\le K`$. Impose error $`\lt\delta_j`$ in the second approximation. For $`|x-j|\le\eta`$, there is then an integer $`h_j`$ with
```math
s_j-1\lt xR/s_j^{h_j}\lt s_j .
```
As $`R`$ grows all $`h_j`$ are positive. Hence every integer $`n=xR`$ in these closed boundary neighborhoods has cancellation by $`s_j`$.

Independently impose enough accuracy in the first approximation that for each $`p\in P`$ there is a positive integer $`m_p`$ with $`|p^{m_p}/R-1|\lt\eta/(2K)`$. For $`k+\eta\le x\le k+1-\eta`$ this gives
```math
kp_k^{m_{p_k}}\lt xR\lt(k+1)p_k^{m_{p_k}}.
```
All integers $`n=xR`$ in the interiors therefore have cancellation by $`p_k`$. The closed boundary neighborhoods and trimmed interiors cover all of $`[2,K]`$. This proves the theorem.

**Consequence for Shiu’s two bounds.** If both eventually held, then for each fixed $`K`$, along the unbounded sequence of scales just constructed,
```math
c\frac{KR}{\log(KR)}\lt G(KR)=G(2R)\lt C\frac{2R}{\log(2R)} .
```
Letting $`R`$ tend to infinity yields $`cK\le2C`$. An integer $`K>2C/c`$ contradicts this. The argument does not choose between failure of the proposed lower bound and failure of the proposed upper bound.
