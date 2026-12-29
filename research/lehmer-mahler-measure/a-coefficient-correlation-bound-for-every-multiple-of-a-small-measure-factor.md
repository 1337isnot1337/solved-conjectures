# A coefficient correlation bound for every multiple of a small-measure factor

Let $`P\in\mathbb Z[X]`$ have degree $`n>0`$, with no zero or root-of-unity root. Write $`h=\log M(P)`$. Multiplicities and all reciprocal signatures are allowed. Let $`Q=\sum_{j=0}^E c_jX^j\ne0`$ be any complex polynomial divisible by $`P`$. One has
```math
 h\ \ge\ \frac n{64E}
        \left(\frac{\max_j|c_j|}{\sum_j|c_j|}\right)^2.                \tag{1}
```
In particular, a factor occupying a fraction $`n/E`$ of a $`k`$-term presentation has logarithmic measure at least $`n/(64Ek^2)`$. Taking $`Q=P`$ gives a degree-independent quadratic bound for every integer polynomial with no zero or cyclotomic roots. For an arbitrary integer host one may take $`P`$ to be its entire noncyclotomic part after removing factors $`X`$, or any one such factor. The degree fraction in (1) then refers to that choice. Earlier estimates in terms of the number of monomials also treat hosts with arbitrarily large cyclotomic parts. [Dobrowolski, Lemma 1 and Proposition 1](https://www.impan.pl/shop/publication/transaction/download/product/83526).

There is a version for any finite list of common multiples $`Q_\nu=\sum_j c_{\nu,j}X^j`$ of degrees at most $`E`$, at least one nonzero. Extend the coefficient lists by zero and put
```math
 g_k=\sum_{\nu,j}c_{\nu,j+k}\overline{c_{\nu,j}},\qquad
 B=\frac{\sum_{k=-E}^E |g_k|}{g_0}\ge1.
```
Then
```math
                          h\ \ge\ \frac{n}{81 E B^2}.                    \tag{2}
```
Cancellations in the correlations can occur both within a multiple and between different multiples. In particular, along a hypothetical sequence with $`h\to0`$, every such family of common multiples of degree $`O(n)`$ must have $`B\gg h^{-1/2}`$. This includes families with complex coefficients of unrestricted size. It does not require the powers of any given root to preserve its field.

## One angular coefficient at the degree of the actual power

Choose the overall sign so the leading coefficient is positive. For a polynomial whose leading or constant coefficient has absolute value at least two we have $`h\ge\log2`$ and both displayed bounds hold since $`n\le E`$. Hence it suffices to treat monic unit polynomials.

First take a nontorsion algebraic unit $`\alpha`$ of degree $`d`$ and total logarithmic measure $`h_\alpha`$. For $`k\ne0`$ let $`b=[\mathbb Q(\alpha^k):\mathbb Q]`$ and $`v=|k|h_\alpha/d`$, the absolute logarithmic height of $`\beta=\alpha^k`$. Write $`u_z=z/|z|`$. Averaging $`u_z^k`$ over the conjugates of $`\alpha`$ gives the average of $`u_w`$ over the $`b`$ distinct conjugates of $`\beta`$. One has
```math
 \left|\frac1b\sum_{w} u_w\right|
 \le
 \sqrt{e^{1/b}\left(2v+\frac{\log(2b)+1/2}{b}\right)}+2v.             \tag{3}
```
Here is a derivation including the repeated-power case. Reflect the $`b`$ distinct roots $`w`$ of the minimal polynomial of $`\beta`$ into the closed disk by $`t_w=\exp(-|\log|w||)u_w`$. For a pair $`w,w'`$, the radial comparison gives
```math
 \log|w-w'|\le\log^+|w|+\log^+|w'|+
                            \log|1-t_w\overline{t_{w'}}|.
```
The integral discriminant is a nonzero integer. Divide its half-logarithm by $`b`$ and sum this inequality; the normalized pair sum on the right is at least $`-(b-1)v`$ after the two radial terms are removed. For $`\rho=e^{-1/b}`$ the inequality $`|1-y|\le\rho^{-1/2}|1-\rho y|`$ on the unit disk costs at most $`1/4`$ in the normalized pair sum. Expanding the smoothed logarithm, the positive diagonal contributes at most $`\tfrac12\log(1/(1-\rho))\le\tfrac12\log(2b)`$. The $`j`$-th negative term is $`-\rho^j|\sum_w t_w^j|^2/(2bj)`$. Retain $`j=1`$ and use $`b^{-1}\sum_w |t_w-u_w|\le2v`$. This proves (3). [Pairwise radial comparison](the-discriminant-forces-a-high-frequency-deficit-in-short-power-traces.md#the-power-order-discriminant-at-the-original-radii).

The apparent degree error in (3) is controlled by the **original** measure at every power. Indeed the relative norm
```math
       \eta=N_{\mathbb Q(\alpha)/\mathbb Q(\alpha^k)}(\alpha)
```
has degree at most $`b`$. The identity $`\eta^k=(\alpha^k)^{d/b}`$ makes it nontorsion. Its total logarithmic measure is at most $`h_\alpha`$ by the height inequality for products of conjugates, or directly by grouping the conjugates over each embedding of the smaller field. Voutier's effective degree bound gives
```math
                 h_\alpha\ \gg\ (\log(3b))^{-3}.                       \tag{4}
```
Small degrees are absorbed in the constant, using the quadratic unit bound. In particular $`\log(2b)/b\ll h_\alpha`$. More strongly, as $`h_\alpha\to0`$ the error $`\log(2b)/b=o(h_\alpha^A)`$ uniformly for *all* nonzero $`k`$ and every fixed $`A>0`$. [Voutier, effective lower bound for the height](https://arxiv.org/abs/1211.3110).

For the full polynomial let $`\mu`$ be the empirical probability measure of the $`n`$ angular projections $`u_z`$ of its roots, with multiplicity. Write $`\widehat\mu(k)=\int u^k\,d\mu(u)`$ and $`L=Eh/n`$. To average (3), an irreducible factor of degree $`d_i`$, measure $`e^{h_i}`$ and multiplicity $`a_i`$ has weight $`a_id_i/n`$. The weighted average of $`|k|h_i/d_i`$ is $`|k|h/n`$, and each $`h_i\le h\le L`$. Cauchy–Schwarz for the weighted square roots, together with (4), yields
```math
          \max_{1\le |k|\le E}|\widehat\mu(k)|\ll \sqrt L+L .
```
Along any sequence with $`L\to0`$, the sharper uniform estimate is
```math
          \max_{1\le |k|\le E}|\widehat\mu(k)|
                      \le(\sqrt2+o(1))\sqrt L.                         \tag{5}
```
Indeed all powered degrees tend uniformly to infinity by (4) and every term $`\log(2b)/b`$ is $`o(h^2)`$. Thus their weighted mean is also $`o(L)`$.

For explicit constants one has $`(\log(2b)+1/2)/b\le32 h_\alpha`$ in (3). To see this let $`e=\deg\eta\le b`$. The left side decreases with $`b\ge2`$ and $`e\ge2`$ since $`\eta`$ is a nontorsion unit. For $`2\le e\le63`$, Dimitrov's bound gives $`h_\alpha\ge\log M(\eta)\ge(\log2)/(4e)`$; indeed apply the disk bound to the signed minimal polynomial with constant coefficient one and use the unit norm. Then $`4(\log126+1/2)/\log2<32`$. For $`e\ge64`$, Voutier bounds the ratio by $`4(\log(2e)+1/2)(\log e)^3/(e(\log\log e)^3)`$. Its logarithmic derivative in $`t=\log e`$ is at most $`4/t-1<0`$, and its value at 64 is below nine. Hence (3) and the same weighted averaging give the explicit bound $`(15/2)\sqrt L+2L`$, since $`34\exp(1/2)<(15/2)^2`$. [Dimitrov's disk bound](https://annals.math.princeton.edu/articles/22975).

## Testing a whole relation and its correlations

For any chosen coefficient index $`j`$, multiply $`Q(z)=0`$ by $`u_z^{-j}/\max(1,|z|)^E`$ and average over all roots of $`P`$. In each summand the multiplier on $`c_a u_z^{a-j}`$ lies in $`[0,1]`$ and differs from one by at most $`E|\log|z||`$. Since the sum of these absolute log radii is $`2h`$,
```math
 \left|c_j+\sum_{a\ne j}c_a\widehat\mu(a-j)\right|
                                   \le 2L\sum_a|c_a|.                  \tag{6}
```
If $`L<1/64`$, the explicit angular estimate and (6) bound the coefficient ratio by $`(15/2)\sqrt L+4L\le8\sqrt L`$. If $`L\ge1/64`$ the same bound holds since the ratio is at most one. This proves (1). In fact for $`L\to0`$ the right side of the coefficient-ratio bound is $`(\sqrt2+o(1))\sqrt L`$. Thus in the regime $`Ek^2h/n=O(1)`$ with $`k\to\infty`$, the quadratic lower bound for $`k`$ nonzero coefficients has asymptotic constant at least $`1/2`$.

For the family of common multiples, the Laurent polynomial
```math
 T(X)=\sum_{k=-E}^E g_kX^k
     =\sum_\nu Q_\nu(X)\overline{Q_\nu(1/\bar X)}
```
vanishes at every root of $`P`$, and $`g_0=\sum_{\nu,j}|c_{\nu,j}|^2>0`$. Applying (1) to $`X^E T(X)`$ at its central coefficient already gives the bound with denominator $`128EB^2`$. For (2), average $`T(z)=0`$ after damping each row by $`\exp(-E|\log|z||)`$. Each radial factor for $`X^k`$ differs from one by at most $`2E|\log|z||`$, and $`|k|\le E`$ throughout. It follows that
```math
       1\le 4LB+(B-1)\max_{1\le |k|\le E}|\widehat\mu(k)|.
```
If $`L<1/81`$, the explicit angular bound gives $`1\le B((15/2)\sqrt L+6L)\le9B\sqrt L`$. Otherwise (2) holds directly. In particular $`\liminf LB^2\ge1/2`$ whenever $`L\to0`$. A bounded correlation cost on a common multiple of degree comparable to $`n`$ suffices for a uniform gap. Whether every hypothetical small-measure input admits such a multiple remains open.

## The small singular directions on compact Salem conjugates

For a Salem polynomial let $`m=n-2`$ and take the normalized sampling matrix $`V_{\zeta,j}=\zeta^j/\sqrt m`$ on the compact conjugates, $`0\le j<m`$. Its Gram matrix has entries given by the angular moments of the compact sites. For $`1\le |k|<m`$ these moments differ from $`\widehat\mu(k)`$ by at most $`4/n`$. Along a hypothetical Salem sequence tending to one this is $`o(\sqrt h)`$ by (4) at $`k=1`$. Thus every choice of $`s`$ columns has squared singular values in
```math
           [\,1-(s-1)(\sqrt2+o(1))\sqrt h,
              \ 1+(s-1)(\sqrt2+o(1))\sqrt h\,].
```
This follows from the absolute row sums of the off-diagonal part of the Gram submatrix. It holds simultaneously for all coordinate sets, including sets chosen from the particular matrix.

For any nonzero coefficient vector $`a`$ satisfying $`\|Va\|_2^2\le b\|a\|_2^2`$ with fixed $`b<1`$, the expansion of the sampled energy in the autocorrelations $`g_k=\sum_j a_{j+k}\bar a_j`$ gives
```math
 \frac{\|a\|_1^2}{\|a\|_2^2}-1\ \ge
 \ \frac{\sum_{k\ne0}|g_k|}{g_0}
       \ \ge\ \frac{1-b}{(\sqrt2+o(1))\sqrt h}.
```
In particular small singular directions already forced by the arithmetic determinant have growing coefficient support. Every $`o(h^{-1/2})`$-column restriction approaches an isometry, even though the full matrix would have at least two singular values tending to zero. This concerns the compact Fourier sampling matrix of the roots. [Two small singular values](compact-fourier-sampling-and-powered-angular-discrepancy-for-salem-numbers.md#two-small-singular-values-on-the-original-sampling-space).

There is also a sampling estimate directly on the algebraic roots in every signature. Use all $`n`$ roots with multiplicity and columns $`0\le j\le E`$, setting
```math
                 A_{z,j}=\frac{z^j}{\sqrt n\,\max(1,|z|)^E}.
```
The entry of $`A^*A`$ in columns $`i,j`$ differs from $`\widehat\mu(j-i)`$ by at most $`4L`$. Indeed the radial part of the product lies in $`[0,1]`$ and differs from one by at most $`2E|\log|z||`$ at each root. For every set $`J`$ of $`s`$ columns, the row sum bound consequently gives
```math
       \|A_J^*A_J-I\|_{\rm op}
           \le 4sL+(s-1)\max_{1\le |k|\le E}|\widehat\mu(k)|.
```
Together with (5) this covers every $`s=o(L^{-1/2})`$-column restriction. It works even when some powers of the conjugates coincide. The exact arithmetic checks include a quartic and a sextic with power-degree drops, as well as families of two common multiples with cancelling correlations. [PARI/GP verifier](verify_coefficient_correlation_bound.gp).
