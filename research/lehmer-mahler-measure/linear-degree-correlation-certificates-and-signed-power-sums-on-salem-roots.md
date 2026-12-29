# Linear-degree correlation certificates and signed power sums on Salem roots

For a degree-$`d`$ polynomial $`P`$ let $`B_E(P)`$ be the infimum, over finite nonzero pools of multiples of degree at most $`E`$, of the coefficient length of their summed autocorrelations divided by its central coefficient. With complex coefficients allowed, for every $`N>d`$ one has
```math
                  B_{N-1}(P)\le 1+\sqrt{\frac{2(N-1)d}{N-d}} .          \tag{1}
```
The square-root order at degree $`E\asymp d`$, with a fixed degree ratio strictly greater than one, is best possible even on a sequence of monic irreducible Salem polynomials of absolute Weil height $`O(\log d/d)`$. Their total logarithmic measures grow. Every positive weight on their compact conjugates has a Fourier coefficient of order one in the same linear window. Signed weights are essential for detecting their growing certificate cost.

## A pool from orthogonal projection

Inside the polynomials of degree less than $`N`$, take an orthonormal coefficient basis for the multiples of $`P`$. The dimension is $`N-d`$. On the circle the sum $`T`$ of the squared absolute values of these basis polynomials is the squared norm of the projection of a character vector of squared norm $`N`$. Thus $`0\le T\le N`$ and $`\int T=N-d`$. It follows that $`\int|T-(N-d)|^2\le d(N-d)`$. There are at most $`2(N-1)`$ nonconstant Fourier coefficients, so Parseval and Cauchy–Schwarz give (1).

For integer $`P`$ the same cost is realized by an integral pool. Let $`A`$ be the integer matrix of the $`N-d`$ consecutive shifts of $`P`$. Then the projection is $`A(A^*A)^{-1}A^*`$. Multiplying by $`\det(A^*A)`$ makes it the sum of integer rank-one matrices $`(A v_I)(A v_I)^*`$, where $`v_I`$ is the signed cofactor null vector of the submatrix on any $`N-d-1`$ chosen rows. Entrywise this is the adjugate form of Cauchy–Binet. Each $`A v_I`$ is an integral multiple and the common positive scaling of the projection leaves the cost unchanged.

## Finite-dimensional duality and the real Salem pair

For a finite set $`Z`$ of distinct circle points let
```math
 \Delta_E(Z)=
 \inf_{\sum_{z\in Z}w_z=1}\;\max_{1\le |k|\le E}
                      \left|\sum_{z\in Z}w_z z^k\right|.
```
The infimum allows signed real weights. Complex weights give the same value by taking real parts, since both frequency signs are tested. Write $`C_Z(X)=\prod_{z\in Z}(X-z)`$. For $`E\ge|Z|`$,
```math
     1+\Delta_E(Z)^{-1}\le B_E(C_Z),\qquad
     B_{2E}(C_Z)\le (1+\Delta_E(Z)^{-1})^2 .                           \tag{2}
```
For the first inequality integrate the vanishing autocorrelation against any of the weights. For the second, the least $`\ell^1`$ norm of coefficients representing the constant function one on $`Z`$ using characters with $`1\le|k|\le E`$ is exactly $`1/\Delta_E(Z)`$. This is the finite-dimensional duality formula for the quotient norm of the restriction map. The map is onto since the columns of exponents one through $`|Z|`$ are an invertible rescaled Vandermonde matrix. Subtract a minimizing representation from the constant one. The result has Laurent width at most $`2E`$, vanishes on $`Z`$, has coefficient length at most $`1+1/\Delta_E(Z)`$ and has coefficient norm at least one from its constant coefficient. Its squared circle magnitude is the required positive autocorrelation. If $`Z`$ is conjugation invariant the interpolant can be taken real by conjugate averaging.

For a Salem number $`\lambda`$ of degree $`d`$ and $`h=\log\lambda`$, pass from $`C_Z`$, the product over all compact conjugates, to the full minimal polynomial by multiplying each member of the pool by the shifted version of
```math
          (1-e^{-mh}X^m)(1-e^{-mh}X^{-m}).
```
This imposes the two real roots. It costs at most $`2m`$ in degree and a relative factor at most $`((1+e^{-mh})/(1-e^{-mh}))^4`$ in the correlation cost, by the Wiener norm upper bound and the circle modulus lower bound. For Salem sequences of growing degree and bounded measure, $`dh\to\infty`$ by the effective Dobrowolski bound. Taking $`m=\lceil\sqrt{d/h}\rceil`$ gives degree overhead $`o(d)`$ and relative cost $`1+o(1)`$. Rational approximation of the real cofactors of the full integral minimal polynomial then gives integral pools with arbitrarily small cost slack. Thus the existence of bounded cost at some fixed linear degree ratio on such a sequence is equivalent to a uniform positive lower bound on $`\Delta_E(Z)`$ at some fixed linear horizon. The known small-height inequality already gives moment upper bounds for uniform positive weights in the genuinely near-one regime. [Coefficient-correlation and angular height inequalities](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md) · [Voutier's degree lower bound](https://doi.org/10.4064/aa-74-1-81-95).

## Positive weights and signed weights can give different answers

Fix $`0<\delta<1/8`$ and, for every prime $`q>3`$, take preliminary sites
```math
  y_j=e\!\left(\frac{j+f(j^3/q)}q\right),\qquad
  e(x)=e^{2\pi i x},\qquad
  f(t)=\frac{2\delta}{\pi}\arcsin(\sin(2\pi t)),\qquad 0\le j\lt q .
```
The periodic triangular function $`f`$ is odd, takes values in $`[-\delta,\delta]`$, and pushes uniform circle measure to uniform measure $`\nu`$ on that interval. The sites other than $`y_0=1`$ occur in conjugate pairs, one a displacement of at most $`\delta`$ grid steps from each nonzero grid label. For any probability measure on these sites the real part of its $`q`$-th moment is at least $`\cos(2\pi\delta)`$.

Nevertheless for each fixed $`A>1`$ there are signed weights of total mass one and total variation $`O_{A,\delta}(1)`$ whose maximum absolute moment over $`1\le|m|\le Aq`$ is $`O_{A,\delta}(q^{-1/2})`$. Choose a real even trigonometric polynomial $`w`$ on the interval with
```math
       \int w(v)e(kv)\,d\nu(v)=\mathbf{1}_{k=0}\qquad(|k|\le\lceil A\rceil).
```
Existence follows by inverting the Gram matrix of these characters on a positive-length interval. Symmetries of the target and interval allow real, even coefficients and values. For $`u=m/q`$, the periodic function $`w(f(t))e(u f(t))`$ has uniformly bounded Wiener norm: its derivative has bounded variation, uniformly for $`|u|\le A`$, as seen on the finitely many smooth pieces. Its Fourier coefficients at nonzero $`l`$ are $`O_{A,\delta}((1+|l|)^{-2})`$ by integration by parts.

Evaluate its Fourier series at $`t=j^3/q`$ and insert $`e(mj/q)`$. Each term with $`q\nmid l`$ has normalized complete sum at most $`2/\sqrt q`$, by Weil's cubic additive character bound. The total of the nonzero multiples of $`q`$ in the Fourier series is $`O_{A,\delta}(q^{-2})`$. The term $`l=0`$ contributes zero unless $`q\mid m`$; for $`m=kq`$ it contributes precisely the specified interval moment. Thus weighting each site by $`w(f(j^3/q))/q`$ gives the desired estimates, including total mass $`1+O(q^{-1/2})`$. Removing the zero index and renormalizing leaves the bounds unchanged. [Weil's additive character bound over a prime field](https://www.cambridge.org/core/books/abs/bounded-gaps-between-primes/weil-exponential-sum-bound/67671DDEA0272CDF690C363F311ECCBC).

## Irreducible Salem realizations and sharpness

The preliminary sites can be moved by $`O(q^{-4})`$ in angle to the compact roots of one monic irreducible Salem polynomial of degree $`d=q+1`$ and house of order a fixed power of $`q`$. Here are details to ensure the construction works simultaneously for every fixed linear degree ratio. Take the positive upper-half angles $`\theta_j`$ in radians, with $`1\le j\le(q-1)/2`$, and $`U(T)=\prod_j(T-2\cos\theta_j)`$. They are $`\gg1/q`$ apart and away from the two endpoints, and their counting discrepancy from uniformly spaced sites is bounded by an absolute constant in counts on every interval of $`[0,\pi]`$. At each endpoint of the angular brackets $`\theta_j\pm q^{-4}`$, the product of distances from the trace to all the other traces is $`\ge q^{-C}`$ for some absolute $`C`$. Indeed clip $`\log|2\cos\theta-2\cos\phi|`$ below at $`-10\log q`$. Its total variation in $`\phi`$ is $`O(\log q)`$ and its uniform integral average is nonnegative, by the circle factorization of the original logarithm. Summation by parts with the counting discrepancy loses at most $`O(\log q)`$ in the total. Every other trace distance is $`\gg q^{-2}`$, and removing the target contribution costs at most $`\log4`$ in this lower bound. The target factor itself has opposite signs at its two endpoints and modulus $`\gg q^{-5}`$.

Take $`s=(q+1)/2`$ and the monic trace Chebyshev polynomial $`C_s`$ given by $`C_s(2\cos\theta)=2\cos(s\theta)`$. In its integral triangular basis round $`C_s-q^{D}U`$ to a monic polynomial $`p(T)\equiv T^s+2\pmod4`$. The uniform error on the interval is at most $`4s`$, so a single sufficiently large absolute constant $`D`$ preserves every sign bracket. The remaining trace root is real and equals $`q^D+O(q)`$ by the coefficient of $`T^{s-1}`$. Eisenstein at two gives irreducibility; the compact trace embeddings where $`T^2-4<0`$ imply that the reciprocal lift is also irreducible. This is precisely the trace rounding construction with the indicated deterministic sites and uniformly separated brackets. [Integral trace rounding and irreducibility proof](the-degree-needed-for-a-bounded-correlation-multiple.md#a-degree-lower-bound-on-genuine-salem-polynomials).

Transport the weights to the corresponding actual compact conjugates. The moment errors through $`Aq`$ are $`O_{A,\delta}(q^{-3})`$, by their uniformly bounded total variation. Every positive weight still has the real part of its $`q`$-th moment at least $`\cos(2\pi\delta)-o(1)`$. The signed weights give $`\Delta_{\lfloor Aq\rfloor}\ll_{A,\delta}q^{-1/2}`$, so every positive pool on the actual minimal polynomial has cost $`\gg_{A,\delta}\sqrt q`$ throughout this window. Together with (1) this proves the sharp order for each fixed ratio greater than one. The construction has total logarithmic Mahler measure $`D\log q+O(1)`$, hence cannot disprove a fixed-cost linear-degree bound when total logarithmic measure tends to zero. For genuine Salem numbers of bounded measure, regular interlacing already supplies an actual linear-degree bounded-cost certificate. [Finite cyclic criterion](finite-cyclic-coefficient-norms-and-regular-interlacing-for-salem-polynomials.md).

The [exact verifier](verify_native_cyclic_correlation_certificates.gp) checks the integral cofactor factors of the projection and its central trace.
