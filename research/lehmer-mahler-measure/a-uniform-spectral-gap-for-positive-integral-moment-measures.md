# A uniform spectral gap for positive measures with integral moments

Let $`\mu`$ be a compactly supported positive measure on the real line with positive integer mass $`K`$ and integral power moments in every degree. Put $`B=\max_{t\in\mathop{\mathrm{supp}}\mu}|t|`$ and $`N_K=\lceil4\exp(8\pi K)\rceil`$. If $`B>2`$, then
```math
              2\mathop{\mathrm{arcosh}}(B/2)>\frac{1}{1000N_K^2}.
```
This holds with any number of exterior components, arbitrarily small mass in each, and no bound on dimension or moment-matrix rank. For a probability measure, $`K=1`$ gives an absolute constant. Integrality of the integrals of all even-indexed trace Chebyshev polynomials suffices. The proof extends the [single-exponential Fourier estimate](an-effective-fourier-gap-for-integral-axial-correlations.md) to arbitrary positive superpositions by using a block on which the second derivative has prescribed size.

## Compact traces and exterior curvature

Write $`C_j(z+z^{-1})=z^j+z^{-j}`$. These polynomials have integer coefficients. On $`[-2,2]`$ take $`t=2\cos\theta`$ and put the full weight of each mass element at each of the two circle points with angles $`\pm2\theta`$. The resulting circle measure $`\sigma`$ has mass at most $`2K`$. Its Fourier coefficients $`c_n`$ are the contributions of $`[-2,2]`$ to $`\int C_{2n}\,d\mu`$.

On the complement put $`s=2\mathop{\mathrm{arcosh}}(|t|/2)`$, let $`\rho`$ be the exterior measure pushed forward by this map, and put $`h=2\mathop{\mathrm{arcosh}}(B/2)`$. For real $`x\ge0`$ define
```math
                  F(x)=2\int_{(0,h]}\cosh(xs)\,d\rho(s).
```
Even indices give $`F(n)+c_n=\int C_{2n}\,d\mu\in\mathbb Z`$. Also
```math
          0\lt F''(0)\le 2Kh^2,\qquad 0\le F'''(x)\le h F''(x).
```
A positive amount of exterior mass lies at some $`s\ge\eta>0`$ since $`B>2`$, so $`F''(x)\to\infty`$. The Fourier block can thus occur arbitrarily far out in the moment sequence.

## A block approximating a Fourier matrix

Write $`N=N_K`$, assume $`h\le1/(1000N^2)`$, and observe $`2Kh^2<1/N`$ since $`K\le N`$. Choose $`x_0\ge0`$ with $`F''(x_0)=1/N`$, and put $`k=\lfloor x_0\rfloor`$. Throughout $`[k,k+2N]`$, the logarithmic derivative estimate gives
```math
          \left|F''(x)-1/N\right|\le(e^{(2N+1)h}-1)/N .
```
Hence for $`0\le u\le2N`$ Taylor's integral remainder gives
```math
 \left|F(k+u)-F(k)-uF'(k)-u^2/(2N)\right|
     \le 2N(e^{(2N+1)h}-1)\le 12N^2h\le 12/1000 .
```
Here $`e^v-1\le2v`$ in the indicated range. With $`e(y)=\exp(2\pi i y)`$, the matrix
```math
 V_{ij}=e\!\left(F(k)+(i+j)F'(k)+(i+j)^2/(2N)\right),
 \qquad 0\le i,j\lt N,
```
equals the Fourier matrix $`(e(ij/N))_{ij}`$ multiplied by unitary diagonal matrices on its two sides. Its operator norm is $`\sqrt N`$. Each $`e(F(k+i+j))`$ is within $`2\pi(12/1000)<1/4`$ of $`V_{ij}`$. Pairing the two matrices entrywise gives
```math
 \mathop{\mathrm{Re}}\sum_{i,j}e(F(k+i+j))\overline{V_{ij}}
                         \ge 3N^2/4 .
```

On the other hand $`e(F(n))=e(-c_n)`$. The latter is the Fourier transform at $`n`$ of the convolution exponential $`\omega=\sum_{a\ge0}(-2\pi i)^a\sigma^{*a}/a!`$, with zeroth term the unit point mass and total variation at most $`e^{4\pi K}`$. For each point on the circle the matrix of its characters at $`k+i+j`$ is a scalar of modulus one times an outer product of two vectors of Euclidean norm $`\sqrt N`$. Its pairing with $`V`$ has absolute value at most $`N^{3/2}`$. Integration gives the upper bound $`e^{4\pi K}N^{3/2}\le N^2/2`$. The contradiction proves the gap.

The same argument applies if the restriction to $`[-2,2]`$ is signed and the exterior restriction has one sign. Use a positive integer $`K`$ bounding total variation and negate the measure if the exterior sign is negative. The compact Fourier norm still uses only total variation and the second derivative still comes from a positive measure.

## Interlacing and trace fields

Suppose $`Q`$ is a monic irreducible integer polynomial of degree $`d`$ with real roots $`t_i`$, at least one outside $`[-2,2]`$. If an integral polynomial $`A`$ of degree $`d-1`$ and leading coefficient $`K>0`$ strictly interlaces $`Q`$, then
```math
               \frac{A(z)}{Q(z)}
                 =\sum_i\frac{w_i}{z-t_i},
       \qquad w_i=\frac{A(t_i)}{Q'(t_i)}>0,\qquad \sum_iw_i=K .
```
The Laurent expansion at infinity has all integral coefficients because $`Q`$ is monic. It gives the power moments of the positive measure with weights $`w_i`$. Equivalently one may use a totally positive element of trace $`K`$ in the trace dual of $`\mathbb Z[t_i]`$. Its conjugates supply the weights and trace duality supplies integral moments. Conversely such weights give the integral numerator $`A`$ on multiplying their Cauchy transform by $`Q`$. [Yatsyna on interlacing polynomials and the trace dual](https://doi.org/10.4171/cmh/459).

For a totally real trace polynomial of a reciprocal irreducible with house $`\lambda`$, we have $`h=2\log\lambda`$. If $`\lambda\to1`$, the minimum positive leading coefficient of an integral strict interlacer tends to infinity, at least logarithmically in $`1/\log\lambda`$, since $`N_K\le5e^{8\pi K}`$. The interlacer $`Q'`$ always has leading coefficient $`d`$. For the pure irreducible Salem model a [lattice argument](normal-compatible-descent.md) gives a stronger bound. The Fourier estimate also permits additional compact spectrum and infinite-support signed measures.

For a Salem trace polynomial, with only one exterior root, every nonzero integral $`A`$ of degree less than $`d`$ gives a signed measure to which the same theorem applies with $`K`$ the ceiling of $`\sum_i |A(t_i)/Q'(t_i)|`$. The exterior residue is nonzero by irreducibility, and one can negate $`A`$ to make it positive. The sum includes the exterior weight. In particular an upper bound independent of degree on the least such sum would give the Salem gap.

## A necessary variation bound for every Salem number

Fix $`q=2^s\ge4`$. For every Salem number $`\lambda`$, let $`Q_m`$ be the characteristic polynomial of the $`m`$th-powered traces, and put $`b_m=\lambda^m+\lambda^{-m}`$. With the branches normalized at infinity, define
```math
 W(z)=\frac{Q_q(z)}{Q_{q/2}(z)},\qquad
 H(z)=\sqrt{z^2-4}\,W(z)^{2/q},\qquad
 K=\frac1{2\pi}\int_{\mathbb R}|\mathop{\mathrm{Im}}H(t+i0)|\,dt .
```
Then the following necessary inequality holds without any ordering or discrepancy hypothesis on the compact traces:
```math
              K>\frac{\log(1/(q\log\lambda))-\log(50000)}{16\pi}.
```
In particular, at each fixed dyadic index, any sequence of Salem numbers tending to one forces the integral of the absolute jump to diverge. The integral includes the exterior interval.

Indeed the [prime-power congruence and root extraction](averaging-prime-power-trace-discrepancies-with-integral-moments.md#why-the-average-retains-integral-coefficients) give $`W\in1+qu\mathbb Z[[u]]`$ and $`W^{2/q}\in1+2u\mathbb Z[[u]]`$, where $`u=1/z`$. In the second step successively take $`s-1`$ square roots, reducing the exponent of two in the congruence by one each time. Also $`\sqrt{1-4u^2}\in1+2u^2\mathbb Z[[u]]`$ by its Catalan expansion. Subtracting the real constant at infinity from $`(z-H(z))/2`$ therefore gives an integral series in positive powers of $`u`$.

Each $`Q_m`$ has simple roots. A coincidence of powered traces would give equal powers of conjugates after a possible inversion. An automorphism taking one of these conjugates to $`\lambda`$ then takes the other to a conjugate of modulus $`\lambda`$, which must equal $`\lambda`$. Also $`Q_q`$ and $`Q_{q/2}`$ have disjoint spectra, since they are irreducible trace polynomials with different largest roots. No root is an endpoint $`\pm2`$. Consequently the only singularities of $`H`$ at the roots of the denominator have exponent $`-2/q>-1`$, and the square-root endpoints are integrable. The constant-subtracted analytic function is the Cauchy transform of the signed measure $`\mathop{\mathrm{Im}}H(t+i0)\,dt/(2\pi)`$ by shrinking a contour around its real cuts. Its moments are all integers by the expansion above.

Above two, only $`(b_{q/2},b_q)`$ contributes. The numerator has one root to the right and the denominator none there, so the upper boundary value of the logarithm of $`W`$ has argument $`\pi`$ on this interval, and $`\mathop{\mathrm{Im}} H>0`$. Below minus two there is no jump. The exterior support radius is $`B=b_q`$ and $`h=2q\log\lambda`$. The signed Fourier proof uses $`N=\lceil4e^{8\pi K}\rceil`$ directly for real total variation $`K`$, since it only needs $`2Kh^2<1/N`$ under its small-$`h`$ hypothesis and $`K\le N`$. Thus $`2q\log\lambda>1/(1000N^2)`$ with $`N\le5e^{8\pi K}`$, proving the claim. An upper bound for this variation uniform along a putative small Salem sequence is still missing.

## Effect of forcing even powers

The [degree reduction](forcing-even-degree-in-lehmers-problem.md) sends a reciprocal polynomial $`P(X)`$ with no roots at $`\pm1`$ to $`\widetilde P(X)=P(X^2)`$. Counting powered traces with their multiplicities gives
```math
                         \widetilde Q_{2m}(t)=Q_m(t)^2 .
```
Above each inverse pair $`z,z^{-1}`$ there are two inverse pairs for $`\widetilde P`$, represented by $`w`$ and $`-w`$ with $`w^2=z`$. Both give the same trace after taking the power $`2m`$. Thus at any dyadic $`q\ge8`$ the function $`\widetilde H`$ for the even-power lift at index $`q`$ equals $`H`$ for the seed at index $`q/2`$, with precisely the same signed measure and total variation. This is valid even if the lifted polynomial factors. For a Salem seed, doubling the degree therefore supplies an even-power representative while preserving the specific variation that the spectral proof must bound.
