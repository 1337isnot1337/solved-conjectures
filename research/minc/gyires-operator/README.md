# Gyires's permanent inequality up to second singular value 1/4

**Partial theorem, 12 December 2026.** [Issue 56](https://github.com/1337isnot1337/solved-conjectures/issues/56) concerns [Cheon and Wanless, Conjecture 20, equation (18), p. 327](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14). The general case remains open. This argument raises the [previous uniform bound](../inequalities/uniform_chord_and_gram.md) on the second singular value from $`1/5000`$ to $`1/4`$. It uses [dimension-free permanent stability](../finite-chord/stability.md) together with Gaussian Hölder applied after cancellation of the linear terms.

Let $`A`$ be a real nonnegative doubly stochastic matrix of order $`n\ge 2`$. Write $`J_{ij}=1/n`$, $`d_n=n!/n^n`$. Assume

```math
 \|A-J\|_{\rm op}\le 1/4.
```

This norm is the second singular value, since $`A`$ fixes the constant vector, preserves its orthogonal complement and is a Euclidean contraction. Then

```math
 d_n\,\max\{\mathrm{per}(AA^t),\mathrm{per}(A^t A)\}
 \le \mathrm{per}(A)^2,
 \tag{1}
```

and consequently

```math
 d_n\big(\mathrm{per}(AA^t)+\mathrm{per}(A^tA)+2\mathrm{per}(A^2)\big)
 \le 4\,\mathrm{per}(A)^2.
```

Both inequalities are strict unless $`A=J`$. Indeed $`\mathrm{per}(A^2)`$ is the inner product of the products of the row forms of $`A`$ and of $`A^t`$ in the Fischer inner product, in which distinct monomials are orthogonal and $`\|x^\alpha\|^2=\alpha!`$. Expanding the product of two lists of linear forms in this inner product pairs the factors in all permutations. Thus the two squared norms are the two Gram permanents, and Cauchy–Schwarz gives the consequence.

For instance $`A=3J/4+P/4`$ for a permutation matrix $`P`$ has $`\|A-J\|_F=\sqrt{n-1}/4`$. Thus the theorem reaches unbounded Frobenius distance. See the [comparison with earlier results and checks](AUDIT.md).

The complementary [diagonal dominance theorem](dominant/README.md) covers matrices admitting a permutation of entries at least one half, with no spectral gap assumption.

A [weighted overlap estimate](overlap/README.md) covers all normalized regular bipartite adjacency matrices without four-cycles and gives a row-dependent criterion for real weights.

## A Gram upper bound

We prove the following estimate. Let $`T`$ be a real symmetric positive semidefinite matrix with $`T\mathbf1=0`$ and $`T\preceq q I`$, where throughout $`q=1/16`$. Put $`R=\mathrm{tr}(T)`$. For $`R\gt0`$,

```math
 \log\frac{\mathrm{per}(J+T)}{d_n}
 \lt
 \begin{cases}
 R/25 & n\ge 8,
 \\ 2R/25 & 2\le n\le 7.
 \end{cases}
 \tag{2}
```

Apply this with $`T=(A-J)(A-J)^t`$ and then with $`A^t`$ in place of $`A`$. In both cases $`R=\|A-J\|_F^2`$. The [stability theorem, (2)](../finite-chord/stability.md) gives $`\log(\mathrm{per}(A)/d_n)\ge R/50`$. In orders two through seven use the stronger bound $`R/(2n)`$ from [Lavi, Theorem 1.2](https://arxiv.org/pdf/2609.29262v1#page=2). Doubling these lower bounds proves (1) for $`R\gt0`$. For $`R=0`$ equality follows by substitution.

## Two expansions

Let $`Z=T^{1/2}g`$ where the entries of $`g`$ are independent complex Gaussians of density $`e^{-|z|^2}/\pi`$. Put $`a_k=\mathbb E|e_k(Z)|^2`$ with $`e_k`$ the elementary symmetric polynomial. Since $`\sum_i Z_i=0`$ almost surely, $`a_1=0`$. For $`u\ge0`$,

```math
 \begin{aligned}
 \Phi(u)&=\mathbb E\prod_i |1+\sqrt u Z_i|^2
           =1+\sum_{k=2}^n a_k u^k,
 \\ F(u)&=\frac{\mathrm{per}(J+uT)}{d_n}
       =1+\sum_{k=2}^n b_k a_k u^k,\qquad
 b_k=\frac{n^k(n-k)!}{n!}.
 \end{aligned}
 \tag{3}
```

The first identity uses circular symmetry to remove terms of different degrees. The Gaussian moment of a product of linear forms against a conjugate product equals their Fischer inner product by integration of monomials. Thus $`a_k`$ is the sum of all order-$`k`$ subpermanents of $`T`$. Expanding the permanent around $`J`$ proves the second identity.

Write $`Q=I-J`$. By [Lavi, Lemma 3.1](https://arxiv.org/pdf/2609.29262v1), applied to $`T/q`$ with zero margins and norm at most one, $`a_k`$ for $`k\ge2`$ is at most the corresponding sum for $`qQ`$ times

```math
 \frac{\|T\|_F^2}{(n-1)q^2}\le \frac{R}{(n-1)q}.
```

For $`0\le t\lt1`$ the permanent of $`(1-t)J+tI`$, divided by $`d_n`$, is $`(1-t)^n\sum_{k=0}^n (nt/(1-t))^k/k!`$ by choosing diagonal terms. Consequently for $`t=uq\lt1`$,

```math
 F(u)-1 \le \frac{16 R}{n-1}
 \left(e^{n L(t)}-1\right),\qquad
 L(t)=\log(1-t)+\frac{t}{1-t}.
 \tag{4}
```

This coefficient comparison is also used in the earlier [spectral argument](../inequalities/gyires_spectral.md). Here it controls the smaller orders and the high degrees.

### Smaller orders

We have $`L(1/16)\lt 1/465`$. Indeed $`L(t)=x-\log(1+x)`$ with $`x=t/(1-t)`$, so one may use $`x^2/2-x^3/3+x^4/4`$ as an upper bound. In (4) at $`u=1`$ we have

```math
 16(e^{n/465}-1) \lt
 \begin{cases}
 (n-1)/25 & 8\le n\le 100,
 \\ 2(n-1)/25 & 2\le n\le 7.
 \end{cases}
```

By convexity it suffices to check the four endpoints. They follow from $`e^x\le 1+x+x^2/(2(1-x/3))`$ for $`0\le x\lt 3`$ by summing the series from degree two. This proves (2) up to order 100.

## Large orders

Assume $`n\ge 100`$ and split the second sum in (3) at $`k=n/12`$. In the low degrees

```math
 \log b_k=\sum_{j=0}^{k-1}-\log(1-j/n)
 \le\frac{k(k-1)}{2(n-k+1)}\le k/22,
```

so $`b_k\le (21/20)^k`$. In the high degrees use positivity and (4). We get

```math
 \begin{aligned}
 F(1)&\le \Phi(21/20)+4^{-n/12}\big(F(4)-1\big),
 \\ 4^{-n/12}\big(F(4)-1\big)&\le
 \frac{16 R}{n-1}\exp\big(n(L(1/4)-(\log4)/12)\big)
 \lt R/1000.
 \end{aligned}
 \tag{5}
```

Indeed $`L(1/4)\lt 47/1000`$ by the same quartic with $`x=1/3`$, and $`\log4\gt 11/8`$ by the first two positive terms of the series for $`4\mathop{\mathrm{arctanh}}(1/3)`$. The exponent is less than $`-n/15`$ and $`e^6\gt(27/10)^6\gt 16\cdot1000/99`$.

It remains to bound $`\Phi(u)`$ at $`u=21/20`$. Write $`t_i=T_{ii}`$, omitting zero coordinates, and $`p_i=q/t_i\ge1`$. Because $`\sum_i Z_i=0`$, multiplying each factor $`|1+\sqrt u Z_i|^2`$ by $`e^{-2\sqrt u\,\mathrm{Re}\, Z_i}`$ preserves the product. Apply [Chen, Dafnis and Paouris, Theorem 1(i)](https://arxiv.org/pdf/1306.2410v2#page=2) to the resulting nonnegative functions of the two-dimensional real vectors $`(\mathrm{Re}\,Z_i,\mathrm{Im}\,Z_i)`$. Their joint covariance is the relevant restriction of $`T\otimes I_2/2`$, at most the block diagonal matrix with blocks $`p_it_i I_2/2=q I_2/2`$. The theorem gives

```math
 \Phi(u)\le\prod_i G_{p_i}(u q)^{1/p_i},\qquad
 G_p(w)=\mathbb E\left[
 |1+\sqrt{w/p}\,g_1|^{2p}
 e^{-2\sqrt{pw}\,\mathrm{Re}\,g_1}\right].
 \tag{6}
```

The [scalar estimate below](#scalar-estimate) gives $`G_p(w)\le 1+(14/25)w^2`$ for every real $`p\ge1`$ and $`0\le w\le1/15`$. Here $`u q=21/320\lt1/15`$. Since $`\sum_i1/p_i=R/q`$,

```math
 \log\Phi(u)\le\frac{14}{25}u^2 q R.
```

Finally $`\Phi(u)\ge1`$, so (5) gives $`\log F(1)\le\log\Phi(u)+R/1000\lt R/25`$. This proves (2) in all remaining orders.

## Scalar estimate

Let $`p\ge1`$. For complex $`z`$ the expression $`|1+z/\sqrt p|^{2p}e^{-2\sqrt p\,\mathrm{Re}\,z}`$ is at most $`e^{|z|^2}`$ by $`1+x\le e^x`$. Inside $`|z|\lt1`$ it is the squared modulus of

```math
 h(z)=(1+z/\sqrt p)^p e^{-\sqrt p z}=\sum_{k\ge0}c_k z^k
```

using the logarithm analytic near zero. Its first coefficients, obtained from $`\log h`$, are

```math
 \begin{aligned}
 c_0&=1,\quad c_1=0,\quad c_2=-1/2,\quad c_3=1/(3\sqrt p),
 \\ c_4&=1/8-1/(4p),\quad c_5=1/(5p^{3/2})-1/(6\sqrt p),
 \\ c_6&=-1/(6p^2)+13/(72p)-1/48 .
 \end{aligned}
```

In particular $`|c_4|\le1/8`$, $`|c_5|\le1/6`$, $`|c_6|\le1/5`$. Averaging on circles of radius approaching one and using the exponential upper bound yields $`\sum_k |c_k|^2\le e`$ by monotone convergence. Hence $`\sum_{k\ge7}|c_k|^2\le e-1-1/4\lt3/2`$. The angular mean at $`|z|^2=s\lt1`$ is at most

```math
 1+\frac{s^2}{4}+\frac{s^3}{9}+\frac{s^4}{64}
 +\frac{s^5}{36}+\frac{s^6}{25}+\frac32 s^7.
```

For $`0\lt w\le1/15`$ take $`z=\sqrt w\,g_1`$, so $`s`$ has exponential law of mean $`w`$. Integrate this polynomial over the whole half-line for an upper bound on the part below one. Bound the part above one by integrating $`e^s`$, which gives $`e^{1-1/w}/(1-w)`$. Therefore

```math
 \frac{G_p(w)-1}{w^2}\le
 \frac12+\frac{2w}{3}+\frac{3w^2}{8}+\frac{10w^3}{3}
 +\frac{144w^4}{5}+7560w^5+
 \frac{e^{1-1/w}}{w^2(1-w)}\lt\frac{14}{25}.
```

The right side before the last comparison increases up to $`1/15`$ by differentiation. At that endpoint use $`e^{14}\gt(27/10)^{14}\gt10^6`$. The case $`w=0`$ is immediate.

See also the [obstruction to choosing a column by minimum Fischer norm](minimum-norm.md). It occurs even within the operator range proved here.
