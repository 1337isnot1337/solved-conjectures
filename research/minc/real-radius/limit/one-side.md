# Signed permanents with only one side diffuse

**Theorem.** Let $`X`$ be a real square matrix with zero row and column sums, let $`r=\|X\|_F`$, and use the following normalizations.

```math
 P_n(X)=\frac{\mathop{\mathrm{per}}(J_n+X)}{n!/n^n},
 \qquad R(X)=\sum_{k=0}^n\sigma_k(X).
```

Here $`J_n`$ has every entry $`1/n`$ and $`\sigma_k`$ sums the permanents of the submatrices with $`k`$ rows and $`k`$ columns, including the empty term. Along every sequence with $`0\lt r\le1`$ and **the largest Euclidean row norm tending to zero**,

```math
 \liminf\frac{\min\{P_n(X),R(X)\}-1}{r^2}\ \ge\ \frac1{200}.
 \tag{1}
```

The column norms need satisfy no further hypothesis. Transposition interchanges the two sides. In particular there is a fixed $`a\gt0`$ such that $`P_n(X),R(X)\ge1+r^2/400`$ for $`r\le1`$ whenever the largest row norm or the largest column norm is at most $`a`$. Otherwise a sequence of failures with $`a\downarrow0`$ would contradict (1).

For [Lavi's limit conjecture](https://hexagonmath.org/pdf/2612.00614v1#page=2) this means every counterexample requires **both** a large row and a large column. These need not intersect in a large entry. The statement applies to the finite permanent with negative entries allowed and to the equivalent matching criterion of Theorem 6.1 in the same paper. It leaves the general conjecture and the finite radii open. [Sources and checks](#sources-and-checks) · [Research issue 141](https://github.com/1337isnot1337/solved-conjectures/issues/141)

## What replaces the determinant

For a real positive semidefinite matrix $`C`$, let $`Y`$ be a mean-zero real Gaussian vector of covariance $`C`$. Define

```math
 H(y)=\prod_j(1+i y_j)e^{-i y_j},\qquad
 G(C)=\mathbb E H(Y).
```

This expectation is real by symmetry. The key estimate, proved in the [Gaussian inequality](phase.md), is

```math
 G(C)\ge1+\frac{\mathrm{tr}\,C}{200}
 \qquad (\mathrm{tr}\,C\le1).
 \tag{2}
```

If $`C=X^TX`$ with $`X`$ centered, then $`\sum_jY_j=0`$ almost surely. Thus the exponential factors in $`H(Y)`$ cancel. The Gaussian need not be spread among the coordinates. For comparison, with both sides diffuse the [Hilbert–Schmidt limit](../hilbert_schmidt_limit.md) gives a determinant instead.

**Approximation.** Under the one-sided hypothesis in (1), if $`\|X\|_{\mathrm{op}}\le b\lt1`$ uniformly and $`n\to\infty`$, then

```math
 R(X)=G(X^TX)+o(1),\qquad
 P_n(X)=G(X^TX)+o(1).
 \tag{3}
```

Write $`x_i`$ for the row vectors. On polynomials in $`u_1,\ldots,u_n`$ let $`\mathcal L`$ give 1 on each squarefree monomial and 0 on the other monomials. Expanding by rows gives

```math
 R(zX)=\mathcal L\left[\prod_i(1+z\langle x_i,u\rangle)\right].
```

For any fixed $`k`$ and real vectors $`v_1,\ldots,v_k`$ each with coordinate sum zero,

```math
 \left|\mathcal L\left[\prod_{j=1}^k\langle v_j,u\rangle\right]\right|
 \le c_k\prod_j\|v_j\|_2.
```

Indeed, use inclusion-exclusion on equalities between the column indices in the expansion. A singleton block contributes zero. In a block of size at least two, Hölder bounds the sum of coordinate products by the product of Euclidean norms. The number of terms depends only on $`k`$.

Take the formal logarithm **before** applying $`\mathcal L`$. The linear term is zero. Its degree-$`d`$ term for $`d\ge2`$ is

```math
 \frac{(-1)^{d-1}z^d}{d}\sum_i\langle x_i,u\rangle^d.
```

Exponentiate again. At each fixed degree, every term using $`d\ge3`$ tends to zero after applying $`\mathcal L`$. Its bound contains the factor $`\sum_i\|x_i\|_2^d=o(1)`$, and all factors of degree at least two are bounded. The remaining series is

```math
 \mathcal L\left[\exp(-z^2u^TCu/2)\right]
 =\mathcal L\left[\mathbb E\exp(i z\langle Y,u\rangle)\right]
 =\mathbb E H(zY).
```

For the last identity use the squarefree terms and the zero coordinate sum. This proves coefficientwise approximation. The coefficients of $`P_n(zX)`$ have the extra weights $`n^k(n-k)!/n!`$, tending to one for fixed $`k`$.

To pass to $`z=1`$, the [uniform coefficient estimate (2)](../hilbert_schmidt_limit.md#uniform-coefficient-estimate) bounds the absolute coefficients of both matrix series by $`K q^k`$ for any fixed $`b\lt q\lt1`$. On $`|z|=1/q`$ we have

```math
 \left|\mathbb E H(zY)\right|\le\mathbb E\exp\left(\|Y\|_2^2/(2q^2)\right)
 =\det(I-C/q^2)^{-1/2}=O_{b,q}(1).
```

Here $`|(1+w)e^{-w}|\le e^{|w|^2/2}`$ follows by taking logarithms, and $`\mathrm{tr}\,C\le1`$ bounds the log determinant using the spectral gap. Cauchy's estimate gives a summable tail also for this series. This proves (3).

## The endpoints

It suffices to work on subsequences where both norms have limits. If $`r\to0`$, apply the same uniform coefficient estimate to $`X/r`$ with coefficient base 2. The linear term vanishes. The quadratic term of $`R(X)`$ is $`r^2/2`$ by the zero line sums, and that of $`P_n(X)`$ is at least as large. Both tails are $`O(r^3)`$. If $`r`$ stays bounded below and the operator norm stays bounded away from one, the order must tend to infinity and (2)–(3) give the conclusion.

It remains to consider $`s=\|X\|_{\mathrm{op}}\to1`$. Write $`X=suv^T+E`$ with a leading pair of real unit singular vectors. Both have coordinate sum zero, $`\|u\|_\infty\to0`$ by the row hypothesis and $`\|E\|_F\le\sqrt{1-s^2}`$. Pass to a subsequence where $`\|v\|_\infty`$ has a limit.

If that limit is zero, both sides are diffuse and the [endpoint theorem](README.md) gives divergence to infinity. Otherwise the [uniform perturbation estimate (1)](README.md#a-uniform-perturbation-estimate) has bounded factor $`L`$ and gives

```math
 P_n(X)=P_n(suv^T)+o(1)\ge P_n((9/10)uv^T)+o(1).
```

The last inequality uses [rank-two monotonicity](../signed_rank_two_unit_ball.md) for all sufficiently late terms. By (3) and the [rank-one estimate](phase.md#one-gaussian-direction), the last permanent has lower limit at least $`(1+81/100)\exp(-81/200)\gt 1.205`$. This proves (1) for $`P_n`$. For $`R`$ one can pad each matrix by zero rows and columns until the finite permanent is within $`r^2/n`$ of the rook sum, using the fixed-degree expansion as in the [endpoint proof](README.md#proof-of-the-theorem). Padding changes neither norm nor the row hypothesis. Here $`n\to\infty`$ since $`r\to1`$.

The same bound for $`R`$ extends to the [rectangular matching function](matching.md) $`F(B)`$ with no line sum assumptions. For the analogous sequence pad by the centering construction there. For each fixed $`B`$ of norm strictly below one, one can make the norm increase, the increase of the largest row norm and the absolute error from $`F(B)`$ arbitrarily small while staying in the ball. Choose the errors to be $`o(\|B\|_F^2)`$ along the sequence. For norm one first scale slightly inwards using continuity.

## Sources and checks

This is a written partial result by OpenAI Codex in Cinna Davis's repository, 12 December 2026. No independent review, external refereeing or Lean verification. The [original audit](audit.md) gives the sources for Sinkhorn's problem and [Lavi's Conjecture 1.3 and (6.14)](https://hexagonmath.org/pdf/2612.00614v1), and the prior-resolution screen. I rechecked the branches, the tracking issues and the author's [current problem record](https://yair-lavi.com/mincs-list/problem-13/index.html). Additional indexed searches used one-sided diffuseness, signed permanent limits, Gaussian products, matching sums and covariance trace bounds. [McCullagh's determinant approximation](https://arxiv.org/abs/1205.5723) and our earlier two-sided estimates do not cover an arbitrary localized column with diffuse rows. I found no matching earlier theorem in this bounded search.

The [rational certificate](one_side.py) is part of the [Gaussian proof](phase.md). It verifies integral bounds and the numerical overlap of the two ranges. Its use and the analytical reductions are described there. The matrix asymptotics above use no numerical cutoff for the order.
