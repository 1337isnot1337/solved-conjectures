# Lih–Wang on an explicit interval independent of the order

**Partial theorem, 12 December 2026.** Let $`A`$ be a nonnegative doubly stochastic matrix of order $`n\ge3`$, $`J_{ij}=1/n`$, and $`d_n=n!/n^n`$. For $`0\le t\le1/32`$,

```math
 \mathrm{per}((1-t)J+tA)\le d_n^{1-t}\mathrm{per}(A)^t
 \le (1-t)d_n+t\,\mathrm{per}(A).
 \tag{1}
```

Both inequalities are strict for $`A\ne J`$ and $`t\gt0`$ in this interval. We also prove [a uniform stability theorem for homogeneous real stable polynomials](stability.md), including the estimate

```math
 \log\frac{\mathrm{per}(A)}{d_n}\ge \frac{\|A-J\|_F^2}{50}.
```

[The original question](https://github.com/1337isnot1337/solved-conjectures/issues/60) asks for the arithmetic chord up to $`t=1/2`$. Our $`t`$ is the coefficient of $`A`$. The [specialist catalogue](https://yair-lavi.com/mincs-list/conjecture-34/index.html) and [Udayan and Somasundaram, equation (3)](https://doi.org/10.1515/spma-2024-0006) use the complementary parameter. The [earlier eventual theorem](../weighted-matching/eventual_weighted_chord.md) gives the arithmetic chord on the full required interval in all sufficiently large orders without specifying a cutoff. The result here works in every order on the shorter interval. We do not conjecture the geometric chord on the entire half-segment. The sharp order-three example has equality in the arithmetic chord at the midpoint with distinct endpoint values.

## Two lower bounds at the endpoint

Write

```math
 B=A-J,\qquad v=\|B\|_F^2,\qquad
 P(t)=\frac{\mathrm{per}(J+tB)}{d_n}.
```

For nonzero $`v`$, the stronger order-dependent conclusion from (11) and (12) of [the stability proof](stability.md) gives

```math
 \log P(1)\ge\frac{n+1}{50n-46}v .
 \tag{2}
```

Indeed the coefficient there is $`c_n/(1+2c_n)`$ with $`c_n=(n+1)/(48(n-1))`$. For large $`v`$ we use

```math
 \log P(1)\ge\frac{v-\log(1+v)}2.
 \tag{3}
```

This removes the additive constant in the [prior large-distance estimate](../weighted-matching/all_regular_chords.md). Set $`b=(1+v)/n=\sum A_{ij}^2/n`$ and $`h(x)=(1-x)\log(1-x)/x`$, extended by continuity. Its series is $`-1+\sum_{\ell\ge1}x^\ell/(\ell(\ell+1))`$, so it is convex with slopes at least $`1/2`$. Average the log of the [multicolumn bound, Lemma 1](../nov20-independent/inequalities/explicit_eventual_zero_diagonal.md), over the choices of $`n-m`$ columns. Jensen with weights $`A_{ij}/n`$ gives

```math
 \log P(1)\ge\log(d_m/d_n)+(n-m)h(b)
 =\sum_{j=m+1}^n\big(h(b)-h(1/j)\big).
```

For $`m=\lfloor 1/b\rfloor`$ this is at least $`\frac12\sum_{j=m+1}^n(b-1/j)`$. The increasing function $`b-1/x`$ is nonnegative on $`[1/b,n]`$. Bounding its integral by the right endpoint sum proves (3).

## An upper bound with the uniform direction removed

Write $`\sigma_k(B)`$ for the sum of all order-$`k`$ subpermanents, including $`\sigma_0=1`$. With $`(n)_k=n(n-1)\cdots(n-k+1)`$ put $`a_k=n^k/(n)_k`$. Then

```math
 P(t)=\sum_{k=0}^n a_k\sigma_k(B)t^k,\qquad
 \sigma_1=0,\quad \sigma_2=v/2,\quad
 \sigma_3=\tfrac23\sum_{ij}B_{ij}^3.
 \tag{4}
```

The last two formulas follow by imposing distinct rows and columns on ordered tuples of entries and dividing by $`k!`$. In inclusion-exclusion any singleton block on either side vanishes by centering. At orders two and three only one block on each side remains, with weights $`(-1)^2`$ and $`2^2`$ respectively.

For $`z\ge0`$ and $`(91/10)z^2\lt1`$ we claim

```math
 \sum_k|\sigma_k(B)|z^k\le (1-(91/10)z^2)^{-v/8}.
 \tag{5}
```

Use the exponential expansion of [the Poisson matching function](../weighted-matching/unbounded_weighted_chord.md) with the **signed centered** matrix $`B`$. Its margins vanish, so the exponential prefactor and all unmatched factors in the matching formula are one. Equivalently apply $`\prod_i(1-x_i\partial_{x_i})\prod_j(1-y_j\partial_{y_j})`$ to $`\exp(z x^T B y)`$ at all variables one. Applying the row operators first and then the column operators gives the polynomial $`\sum_k\sigma_k(B)z^k`$. In the exponential series each multiset of edges instead acquires a factor $`1-d`$ at each vertex of degree $`d`$.

Take absolute values termwise in this series. Use $`D=(|B_{ij}|)`$ and independent copies $`X_i`$ of a centered two-point variable with values $`1+\sqrt2`$ and $`1-\sqrt2`$. Its moments dominate $`|1-d|`$ by the recurrence $`m_d=2m_{d-1}+m_{d-2}`$ with $`m_0=1,m_1=0`$. Replace the row factors by these moments. The remaining absolute column factors sum exactly by $`\sum_{d\ge0}|1-d|w^d/d!=2+(w-1)e^w`$. All series converge absolutely. Thus

```math
 \sum_k|\sigma_k(B)|z^k
 \le\mathbb E\prod_j[2+(w_j-1)e^{w_j}]
 \le\mathbb E\exp((7/10)z^2\|D^T X\|^2),
 \qquad w=zD^T X .
```

We used the scalar estimate in the cited Poisson argument. The same argument gives $`\mathbb E e^{uX_i}\le e^{1.61u^2/2}`$ by [Kearns–Saul](https://arxiv.org/abs/1405.4496). Introduce a standard real Gaussian vector $`g`$ independent of $`X`$ to linearize the quadratic exponential as the conditional expectation of $`\exp(\sqrt{7/5}\,z X^T Dg)`$. Averaging over $`X`$ first bounds it after integration by

```math
 \det(I-(91/40)z^2 D^T D)^{-1/2},
```

since $`(7/5)1.61\lt91/40`$. Both margins of $`D`$ are at most two, so all eigenvalues of $`D^T D`$ are in $`[0,4]`$, with sum $`v`$. Bounding the convex negative log of each linear factor by its chord on this interval proves (5).

## Comparison on the short segment

Assume $`v\gt0`$ and $`0\lt t\le1/32`$. If $`v\ge4`$, then (3) gives $`\log P(1)\gt7v/24`$ since $`\log5\lt5/3`$ and $`\log(1+v)/v`$ decreases. The geometric mean of the largest $`k`$ integers from one to $`n`$ is at least $`(n!)^{1/n}\ge n/e`$. Hence $`a_k\le e^k`$. Use (5) at $`z=et`$ with $`(91/10)e^2\lt69`$. We obtain

```math
 \log P(t)\le\frac{69v t^2}{8(1-69/1024)}
 \lt \frac{28}{3}v t^2\le t\log P(1).
```

For $`0\lt v\le4`$, (5) at $`z=1/4`$ and convexity in $`v`$ give

```math
 \sum_{k\ge4}|\sigma_k(B)|4^{-k}
 \le (160/69)^{v/8}-1-v/32\le v/10,
```

using $`\sqrt{160/69}\le61/40`$. If $`n\ge4`$, the maximum of $`a_k(4t)^k`$ on $`4\le k\le n`$ is at four. Indeed the ratios increase, so it suffices to compare the endpoints. For $`n\ge5`$ their ratio, last over first, is at most $`(n/8)^{n-4}/(n-4)!`$. This is below one directly for five and six, and follows from $`e n\lt8(n-4)`$ for $`n\ge7`$ and the factorial bound.

Together with (4) and $`|B_{ij}|\le1`$ this gives

```math
 \frac{\log P(t)}{v t^2}\le
 \frac{n}{2(n-1)}+\frac{a_3}{48}+\frac{a_4}{40}
 \lt \frac{32(n+1)}{50n-46}.
```

For the strict inequality multiply the difference by $`240(n-1)(n-2)(n-3)(50n-46)`$. Its coefficients in the basis $`\binom{n-4}{j}`$, for $`0\le j\le4`$, are $`11104,156416,240760,139416,27120`$. For $`n=3`$ omit the fourth-order term and check $`3/4+4.5/48\lt128/104`$. Thus (2) again proves $`\log P(t)\lt t\log P(1)`$. This proves the first inequality of (1), and the other follows by weighted AM–GM. The flat and zero-parameter cases are immediate.

## Checks and status

Run `python3 research/minc/finite-chord/check.py` and `python3 research/minc/finite-chord/check_stability.py`. The [audit](AUDIT.md) covers the separate [mixed-discriminant question](https://github.com/1337isnot1337/solved-conjectures/issues/1698). The [original checks](check.py) and [extended checks](check_stability.py) exercise the trace identities with noncommuting matrices, the reweighting inequalities, the centered coefficient formulas and the polynomial comparisons. They are not required as premises of the proofs. Neither argument has independent review or Lean verification. This is a research checkpoint. No all-order solution of the original half-segment problem is claimed.
