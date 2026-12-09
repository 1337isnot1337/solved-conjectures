# Integer moments with finitely many rotating expanding conjugates

Let $`\nu`$ be a finite complex measure on the unit circle, and suppose
```math
         \int z^j\,d\nu(z)+\sum_{i=1}^r a_i\beta_i^j\in\mathbb Z
                       \qquad (j\ge0).
```
Here $`1\le r\le R`$, the bases $`\beta_i`$ are distinct with $`|\beta_i|>1`$, and every coefficient is nonzero. If $`\|\nu\|_{\rm TV}\le K`$ and $`\sum_i|a_i|\le K`$ for $`K\ge1`$, there is an effective lower bound for $`h=\max_i\log|\beta_i|`$ depending only on $`R,K`$. The signs of real coefficients and the separation and directions of the complex bases may vary freely. Contributions from inside the unit disk can be included in $`\nu`$, since $`\beta^j`$ is the $`j`$th circle moment of the Poisson probability at $`\beta`$.

For instance one may take
```math
 C_R=24R\,2^{8R}18^R,\quad N=\lceil4e^{4\pi K}\rceil,\quad
 \tau=(1000 C_R N^2)^{-1},\quad T=\lceil2\pi/\tau\rceil,\qquad
                             h>\tau/T^R.
```
In particular $`\log(1/h)\ll(R+1)(K+R)`$ whenever $`h<1`$, with an absolute implied constant. If all expanding bases are real, one can use $`h>\tau/2`$ and obtain $`\log(1/h)\ll K+R`$.

## Derivative control at bounded exponential order

Suppose $`Y(u)=\sum_{i=1}^s b_i e^{\gamma_i u}`$ with distinct $`|\gamma_i|\le2`$ and $`s\le R`$. Then
```math
             \max_{|u|\le1,\ u\in\mathbb R}|Y'(u)|
                   \le C_R\max_{-1\le v\le0}|Y(v)|.
```
The estimate is uniform as exponents collide. Put $`\Delta=1/(8R)`$ and $`z_i=e^{-\Delta\gamma_i}`$. These nodes are distinct and lie within distance $`e^{1/4}-1<1/3`$ of one. For real $`|u|\le1`$, interpolate
```math
                 g_u(z)=-8R\log(z)\,z^{-8Ru}
```
on these nodes, using the logarithm near one. On the circle $`|z-1|=1/2`$ its magnitude is at most $`8R\,2^{8R}`$, since $`|\log z|\le\log2`$. The Newton divided difference on $`j+1`$ nodes is the contour integral of $`g_u(z)/\prod_{k=1}^{j+1}(z-z_k)`$ divided by $`2\pi i`$, hence has magnitude at most $`3\cdot8R\,2^{8R}6^j`$. The sum of absolute coefficients of $`\prod_{k=1}^j(z-z_k)`$ is at most $`3^j`$. The interpolating polynomial $`\sum_\ell d_\ell z^\ell`$ has sum of absolute coefficients at most $`C_R`$. The exact interpolation identity gives $`Y'(u)=\sum_\ell d_\ell Y(-\ell\Delta)`$, proving the estimate. This direct calculation supplies the constants used below. [Nazarov on interval estimates for exponential polynomials](https://www.mathnet.ru/php/archive.phtml?jrnid=aa&option_lang=eng&paperid=397&wshow=paper).

## Aligning the phases and locating a Fourier block

The expanding sum is real for real integer indices. Indeed its difference from its complex conjugate is a bounded sequence by the hypotheses. No nonzero linear combination of distinct expanding powers can be bounded: divide by the largest modulus to the power $`j`$ and take the mean square over $`j`$. Cross terms of distinct phases average to zero, leaving a positive sum of squared coefficients at that modulus. Thus the expanding terms are closed under conjugation with paired coefficients.

Assume $`h\le\tau/T^R`$. Partition the $`r`$-dimensional phase torus into $`T^r`$ equal boxes and compare the first $`T^r+1`$ multiples of the phase vector. Their difference gives $`1\le m\le T^r`$ for which all principal arguments of $`\beta_i^m`$ have absolute value at most $`\tau`$. In the real case take $`m=2`$ and assume $`h\le\tau/2`$. In both cases all principal logarithms $`w_i=\log(\beta_i^m)`$ satisfy $`0<\mathop{\mathrm{Re}}w_i\le\tau`$ and $`|w_i|\le2\tau`$. Choose $`0\le b<m`$ so that after grouping equal powered bases at least one coefficient in
```math
                    F(x)=\sum_i a_i\beta_i^b e^{w_i x}
```
is nonzero. Within any class of equal powered bases, the original bases differ by distinct $`m`$th roots of unity, so the discrete Fourier transform of their nonzero coefficient vector cannot vanish at every offset. The principal logarithms respect conjugation and $`F`$ is real on the real axis.

Now $`|F''(x)|\le24K\tau^2<1/N`$ on $`[0,1/\tau]`$, while $`|F''|`$ is unbounded. For the latter fact use the same dominant-real-part argument, with the continuous mean square of the distinct frequencies; differentiating twice multiplies each surviving coefficient by its nonzero squared logarithm. Let $`x_0`$ be the first nonnegative point at which $`|F''|=1/N`$. Apply the derivative estimate to $`Y(u)=F''(x_0+u/\tau)`$. On the preceding scaled unit interval its modulus is at most $`1/N`$. Thus
```math
        |F'''(x)|\le\tau C_R/N\qquad (|x-x_0|\le1/\tau).
```
Put $`k=\lfloor x_0\rfloor`$ and $`\eta=\mathop{\mathrm{sgn}}F''(x_0)`$. Taylor's integral remainder gives, for $`0\le u\le2N`$,
```math
 \left|F(k+u)-F(k)-uF'(k)-\eta u^2/(2N)\right|
               \le 6C_R N^2\tau\le 6/1000 .
```
The basis for the estimate is $`|F''(k+v)-\eta/N|\le (2N+1)\tau C_R/N`$ throughout the block.

By the integer hypothesis $`\exp(2\pi iF(j))`$ is the Fourier transform at $`j`$ of a circle measure of total variation at most $`e^{2\pi K}`$: take the convolution exponential of $`-2\pi i`$ times the image of $`z^b\,d\nu(z)`$ under $`z\mapsto z^m`$. The preceding Taylor bound puts the $`N`$ by $`N`$ matrix of these phases at indices $`k+i+j`$ within $`1/4`$ entrywise of the Fourier matrix of sign $`\eta`$ multiplied by unit diagonal factors. Pairing them gives a real part at least $`3N^2/4`$. The [Fourier matrix bound](a-uniform-spectral-gap-for-positive-integral-moment-measures.md#a-block-approximating-a-fourier-matrix) instead gives at most $`e^{2\pi K}N^{3/2}\le N^2/2`$. This proves the gap.

There is also a finite obstruction to approximate integrality. Keep the norm and small-$`h`$ bounds above, and take real $`c_j=\int z^j d\nu`$ and a real expanding sum at integer times. Set $`A_j=c_j+\sum_i a_i\beta_i^j`$ without imposing integrality. For the same integer block $`k`$, step $`m`$ and offset $`b`$, the argument gives
```math
  \frac1{N^2}\sum_{i,j=0}^{N-1}
        \mathop{\mathrm{dist}}\big(A_{m(k+i+j)+b},\mathbb Z\big)
              \ge \frac1{8\pi}.
```
Indeed the matrix pairing for the expanding phases has real part at least $`3N^2/4`$ and the corresponding pairing for the negative compact phases has absolute value at most $`N^2/2`$. Their entrywise difference is at most $`2\pi`$ times the displayed distance. Thus even uniformly small errors in all moments cannot circumvent the estimate. The starting index is selected by the curvature crossing and can depend on the exterior weights.

## Polynomial growth of exterior coefficients

For the expanding conjugates of a single algebraic unit, bounded compact variation forces a stronger lower bound. With a fixed number of expanding conjugates, the logarithm of one plus the total exterior amplitude grows at least as the square of $`\ln(1/h)`$ for small $`h`$. [The squared-logarithmic estimate](squared-logarithmic-exterior-cost-of-integral-recurrences.md).

The same qualitative gap holds if $`\|\nu\|_{\rm TV}\le K`$ and $`\sum_i |a_i|\le H h^{-A}`$ for fixed $`K,H,A,R`$, with $`A\ge0`$. To verify this for $`0<h<1`$, put $`\epsilon=h^{1/(R+1)}`$. The box argument gives $`1\le m\ll_R\epsilon^{-R}`$ such that every $`m`$th-powered argument is $`O(\epsilon)`$. Then $`mh\ll_R\epsilon`$, so $`|\beta_i^m-1|\ll_R\epsilon`$ for all $`i`$.

Choose an integer $`d>(R+1)A`$. Apply the integral forward difference $`(S^m-1)^d`$, with $`S`$ the index shift, to the original integer sequence. This multiplies the compact measure by $`(z^m-1)^d`$, giving norm at most $`2^d K`$. Each expanding coefficient is multiplied by $`(\beta_i^m-1)^d`$, retaining its distinct base and remaining nonzero. Their total magnitude is now $`O_{R,d}(Hh^{d/(R+1)-A})`$. The proved theorem rules out any sequence with $`h\to0`$ under the stated bounds.

The estimate also allows finitely many exceptional unit-circle modes whose coefficients are as large as $`Hh^{-A}`$, in addition to a compact measure of variation $`K`$. Include their phases in the simultaneous approximation, using the total number of listed phases in place of $`R`$, and apply the same high-order difference. Their surviving coefficients are now uniformly bounded and can be added back to the compact measure. For fixed mode counts, $`H`$ and $`A`$, the effective logarithmic bound shows that along a sequence tending to one the variation of the remaining compact measure must grow at least as $`c\log(1/h)-O(1)`$ for some $`c>0`$. This detects growth spread beyond any fixed set of polynomially large exceptional modes.

## Trace duals and indefinite integral isometries

For any algebraic integer $`\alpha`$ with at least one expanding conjugate take a nonzero element $`v`$ of the trace dual of $`\mathbb Z[\alpha]`$. The moments $`\mathop{\mathrm{Tr}}(v\alpha^j)`$ are integers, and the coefficients of the distinct exponential bases are the conjugates of $`v`$. Thus for a bounded number of expanding conjugates it suffices to bound the sum of absolute weights over the nonexpanding embeddings uniformly and over the expanding embeddings by a fixed polynomial in the inverse logarithm of the house. If $`\alpha`$ is reciprocal this includes nonreal expanding pairs. Existence of such weights for arbitrary inputs remains open.

For an integral semisimple isometry $`U`$ of a real form $`J`$ of signature $`(p,r)`$, the expanding eigenspaces have total complex dimension at most $`\min(p,r)`$. Indeed the real expanding subspace is totally isotropic by invariance of $`J`$ and the reciprocal pairing of eigenspaces. Choose an adapted Euclidean inner product $`B`$ for which $`U`$ is normal and $`J(v,w)=B(v,Lw)`$ with $`\|L\|\le1`$. Such a choice can be made by taking an inner product making $`U`$ normal on the expanding subspace and the dual inner product via $`J`$ on the contracting subspace. On the remaining unit-modulus subspace the closure of the powers is compact. Average an inner product there, then scale it so that the operator representing $`J`$ has norm at most one. Take the orthogonal sum, using the dual pairing on the first two subspaces.

For lattice marks $`v,w`$, on an integral lattice the integers $`J(w,U^j v)`$ have spectral coefficients $`B(P_\beta Lw,P_\beta v)`$ with the Hermitian extension of $`B`$ conjugate-linear in the first argument. Here $`P_\beta`$ denotes orthogonal projection onto the complex eigenspace at $`\beta`$. Cauchy–Schwarz bounds the sum of all absolute coefficients by $`\|w\|_B\|v\|_B`$. If the marks detect an expanding mode and their norm product is bounded, the theorem gives a uniform lower bound for the largest detected expanding modulus, including in signature $`(p,2)`$. A unit value of an individual bilinear pairing alone gives no upper bound for that norm product.

The bound on the number of modes matters. Give each of the $`2r`$ roots of $`X^{2r}-3X^r+1`$ weight $`1/r`$. Their moments vanish unless $`r`$ divides the index. At index $`rj`$ the moment is the integer $`u^j+u^{-j}`$, where $`u=(3+\sqrt5)/2`$. Total variation is two and the expanding logarithms are $`\log(u)/r`$. Here the number of distinct expanding modes grows with $`r`$.

## Continuous signed exterior spectrum with boundedly many sign changes

Let $`\gamma`$ be a nonzero real signed measure on $`(0,h]`$, and suppose the integer moments now have the form
```math
               \int z^j\,d\nu(z)+2\int\cosh(js)\,d\gamma(s)
                       \in\mathbb Z,\qquad j\ge0 .
```
Assume $`\|\nu\|_{\rm TV},\|\gamma\|_{\rm TV}\le K`$ with $`K\ge1`$. Suppose there are $`r`$ thresholds in $`[0,h]`$, with repetitions allowed, such that multiplying $`\gamma`$ by the product of the $`r`$ linear factors at those thresholds gives a measure of one sign. Then $`\log(1/h)\ll K+r+1`$ for $`h<1`$. Adjacent sign regions may touch. This condition applies to a finite number of signed intervals even if they have infinitely many spectral points.

For the derivative estimate let $`Y(u)=\int_{[-1,1]} e^{su}\,d\sigma(s)`$, where $`\sigma`$ has $`l`$ sign thresholds. Put $`\Delta=1/(8(l+1))`$, change variables by $`y=e^{-\Delta s}`$, and denote the transported measure by $`\rho`$. If $`B=\sup_{[-1,0]}|Y|`$, then $`|\int y^j d\rho|\le B`$ through degree $`l`$. Let $`P`$ be the monic polynomial with roots the transported thresholds. Its coefficient absolute sum is at most $`3^l`$. Because $`P\,d\rho`$ has one sign,
```math
                   \int |P|\,d|\rho|\le 3^l B .
```
Interpolate $`g_u(y)=-\Delta^{-1}\log(y)y^{-u/\Delta}`$ at the $`l`$ thresholds, with multiplicities, by a polynomial $`T`$ of degree below $`l`$. On the same contour as above $`|g_u|\le G=8(l+1)2^{8(l+1)}`$ for $`|u|\le1`$. The Newton formula bounds the coefficient absolute sum of $`T`$ by $`3G\sum_{j<l}18^j`$, with the sum over nonnegative $`j`$. The contour remainder bounds $`|g_u(y)-T(y)|\le3G6^l |P(y)|`$ on the support. Integrating gives $`|Y'(u)|\le6G18^l B`$, also for $`l=0`$ using $`P=1,T=0`$.

Take $`F(x)=2\int\cosh(xs)d\gamma(s)`$. Its second derivative is unbounded along the nonnegative integers. Indeed it is the power-moment sequence of the symmetrized measure $`s^2 d\gamma(s)`$ transported to $`y=e^{\pm s}`$. This real signed measure has nonzero restriction to $`(1,\infty)`$. If its moments were bounded, its Cauchy series at infinity would extend holomorphically and with real boundary values across $`(1,\infty)`$, forcing that restriction to vanish by Stieltjes inversion. Thus for small $`h`$ there is again a first $`|F''(x_0)|=1/N`$ beyond $`1/h`$, since $`|F''|\le 2eKh^2`$ up to $`1/h`$. The Laplace transform $`F''(x_0+u/h)`$ on normalized rates has at most $`2r`$ thresholds, by reflecting the $`r`$ original ones about zero and multiplying by the positive exponential weight and squared rate. The preceding derivative estimate and the same Fourier pairing apply with $`\tau=h`$ and $`C=6G18^{2r}`$ evaluated at $`l=2r`$. Values $`h\le(1000 C N^2)^{-1}`$ are impossible. Taking logarithms proves the assertion.

## The compact Fourier cost of a Salem trace

In the Fourier-matrix argument, suppose the compact sequence $`c_j`$ is real and bounded and the phases $`\exp(-2\pi i c_j)`$ are the circle Fourier coefficients of a measure of total variation $`B`$. Passing to a residue class of indices preserves this norm bound. Forward differences of order $`d`$ replace it by at most $`B^{2^d}`$, since multiplying Fourier sequences corresponds to convolution, shifts preserve the bound, and conjugation inverts a phase. Thus $`N\ge4B^2`$ suffices in the proof whenever the expanding coefficients also satisfy $`24K\tau^2<1/N`$.

For the unit-modulus conjugates $`z_j,\overline{z_j}`$ of an irreducible Salem polynomial, consider $`c_k=\sum_j2\mathop{\mathrm{Re}}(a_j z_j^k)`$. Its least possible phase-measure norm is exactly
```math
       B=\prod_j b(4\pi|a_j|),\qquad
       b(u)=\sum_{l\in\mathbb Z}
              \left|\widehat{\exp(iu\cos\theta)}(l)\right|.
```
Indeed the $`z_j`$ are multiplicatively independent even modulo roots of unity. In a putative relation, send one of them to the Salem number by a Galois automorphism. Every other listed representative still has modulus one, as it and its inverse are different from the chosen element. Taking absolute values makes the chosen exponent zero. Expanding the absolutely convergent one-angle Fourier series and multiplying therefore gives distinct circle atoms with the indicated coefficient products. Any competing measure representing the phases at nonnegative indices already has these same atoms: modulate its coefficients by the inverse of a fixed frequency and take their Cesàro mean. Integration against the measure then extracts the mass of that singleton by dominated convergence.

There is an absolute constant $`C`$ such that $`\log b(u)\le C\log(1+u)`$ for $`u\ge0`$. For $`u\le1`$, use the exponential series bound $`b(u)\le e^u`$. For $`u\ge1`$, Parseval for the function and its derivative gives the squared coefficient sum one and the squared coefficient sum weighted by $`l^2`$ equal to $`u^2/2`$. Weighted Cauchy–Schwarz and $`\sum_l(1+l^2/u^2)^{-1}\le1+\pi u`$ give $`b(u)\le\sqrt{3(1+\pi u)/2}`$.

For instance, consider an integral Salem trace correlation with a nonzero real expanding coefficient, a contracting coefficient, and the compact part just described. If the two real coefficients are $`O(h^{-A})`$ at $`h=\log\lambda`$, then along any sequence with $`h\to0`$ one necessarily has
```math
             \sum_j\log(1+|a_j|)\ \ge\ c_A\log(1/h)-O(1)
```
for some $`c_A>0`$, with the additive constant allowed to depend on the amplitude bound. Apply a fixed order $`d>A`$ of ordinary forward differences to bound both real coefficients. The contracting term now contributes a bounded Poisson measure. The differenced compact amplitudes are at most $`2^d |a_j|`$, so the logarithm of the phase-measure norm is at most $`O_A(1+\sum_j\log(1+|a_j|))`$. The real-base Fourier gap with $`N`$ proportional to the square of that norm proves the inequality. This bounds the cost even when unusually large individual compact weights would dominate their absolute sum.

In fact $`\log b(u)\asymp\log(1+u)`$. For large $`u`$, every Fourier coefficient has magnitude $`O(u^{-1/3})`$, uniformly in the frequency. Remove the arcs $`|\cos\theta|\le u^{-1/3}`$, whose total length is $`O(u^{-1/3})`$. On each remaining interval the oscillatory phase $`u\cos\theta-l\theta`$ has second derivative of constant sign and magnitude at least $`u^{2/3}`$. The second derivative bound gives the same estimate there: the part with first derivative of magnitude below $`u^{1/3}`$ has length at most $`2u^{-1/3}`$, and integration by parts on each side costs $`O(u^{-1/3})`$ by monotonicity. Parseval now gives $`1\le b(u)\,O(u^{-1/3})`$. Near zero the constant and two first Fourier coefficients give $`b(u)\ge1+u-O(u^2)`$ by Taylor expansion. On every compact subinterval of $`(0,\infty)`$, $`b`$ is continuous in the Fourier absolute-sum norm and strictly greater than one, since equality between its coefficient absolute sum and quadratic norm would give a single character. This proves the matching logarithmic growth.

A tail version counts only the compact weights beyond any fixed number $`J`$ of exceptions. Assume also that each exceptional weight is $`O(h^{-A})`$. Align those $`J`$ phases with the expanding phase and use the integral differences from the polynomial-growth proof. The exceptional modes then have bounded total variation. The other amplitudes are multiplied by factors of magnitude at most $`2^d`$, with $`d`$ fixed in terms of $`J,A`$. The product upper bound applies to them, including after regrouping any coincident angles. Thus the same logarithmic lower bound holds for the sum over the nonexceptional weights, with a constant depending on $`J,A`$. If the weights are all polynomially bounded, the exceptions may be the $`J`$ largest. In particular, on a putative Salem sequence tending to one, a uniformly bounded or sublogarithmic tail of these log weights is impossible under that amplitude hypothesis.
