# How long a cyclotomic trace lattice can agree with a Salem field

Let $`\lambda=e^H\le B`$ be a Salem number of degree $`2n`$, let $`t=\lambda+\lambda^{-1}`$ and set $`\delta=1-\lambda^{-1}`$. Write $`s_j=\mathrm{Tr}_{\mathbb Q(t)/\mathbb Q}C_j(t)`$ for $`j\ge1`$, where $`C_j(z+z^{-1})=z^j+z^{-j}`$. The following statements are uniform as $`n\to\infty`$ at a fixed ceiling $`B`$. Fix $`0<\epsilon<1`$.

* If $`\lambda^K\le(2-\epsilon)n\delta`$, a product of cyclotomic polynomials of **degree exactly $`2n`$** has the native power sums $`s_1,\ldots,s_K`$. Both real roots of unity have even multiplicities. Thus its roots can be paired into $`n`$ real traces, the conjugates with multiplicity of an integer in a product of totally real cyclotomic fields.
* On polynomials of degree at most $`\lfloor K/2\rfloor`$, this model realizes the **saturated integral lattice in the original Salem trace field** with its exact trace pairing. It also realizes every shifted pairing $`\mathrm{Tr}(A(t)P(t)Q(t))`$ with $`\deg A+\deg P+\deg Q\le K`$.
* If $`\lambda^K\ge(2+\epsilon)n(1-\lambda^{-2})`$, even a positive measure on the unit circle of mass $`2n`$ cannot have those moments. For the positive-measure problem the converse holds when $`\lambda^K\le(2-\epsilon)n(1-\lambda^{-2})`$.

In particular the largest cyclotomically reproducible prefix satisfies $`KH=\log(n\delta)+O_B(1)`$, also along any hypothetical sequence with $`\lambda\to1`$. The bounded uncertainty is in logarithmic time $`KH`$. The comparison ring is generally reducible. This result identifies precisely the leading time scale on which the integral trace pairing can agree with a compact spectrum. It does not bound the number of short powers by $`O(\log n)`$.

If each cyclotomic factor can occur at most $`\lceil\log^{30}(3n)\rceil`$ times, the largest reproducible prefix instead satisfies $`KH=\tfrac12\log n+O_B(\log\log(3n))`$ with the same degree and integral trace pairing. At $`KH=a\log n+O_B(1)`$ for fixed $`1/2<a<1`$, the least required multiplicity is $`n^{2a-1+o(1)}`$. [Integer points with bounded multiplicity](multiplicity-in-the-integer-polytope-of-compact-salem-moments.md).

The earlier cyclotomic correction bound permits an arbitrary added degree and gives asymptotics at fixed input. A different construction attains a long prescribed *zero* prefix on nonintegral irreducible inputs. Here the prescribed data are all the actual Newton sums of **each integral Salem input**, the degree is fixed to the native degree, and the integral power lattice is retained. [Cyclotomic correction and the finite Dold construction](the-degree-cost-of-cyclotomic-trace-cancellation.md). [The prescribed-zero construction and its Gram bound](how-many-initial-newton-sums-can-hide-a-salem-pair.md).

## Uniform cost of the integral construction

Put $`L=\log(3n)`$. Every power of a Salem number has degree $`2n`$, since the conjugate fiber over its largest root is a singleton and all fibers have the same size. Applying the reflected discriminant estimate to the powered polynomial bounds the sum of the compact roots at time $`j`$ by $`O(\sqrt{n(L+jH)}+1)`$. Indeed the two reflected real roots both equal $`\lambda^{-j}`$. Therefore
```math
 s_j=\lambda^j+O(\sqrt{nL})\qquad(1\le j,\ jH\le2L).
```
Dobrowolski gives $`H\gg L^{-3}`$, so all the times in this range are $`O(L^4)`$. [Reflected power sum estimate](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md#a-small-nonzero-relative-trace-at-a-controlled-power). [Dobrowolski's inequality](https://doi.org/10.4064/aa-34-4-391-401).

Define $`a_m=m^{-1}\sum_{j\mid m}\mu(m/j)s_j`$. These are integers by successively factoring the integral reversed minimal polynomial at zero into $`\prod_{m\ge1}(1-X^m)^{a_m}`$ as a formal power series. For $`\lambda^K=O_B(n)`$ every proper divisor $`j\mid m\le K`$ has $`\lambda^j\ll_B\sqrt n`$. Thus
```math
 |ma_m-\lambda^m|\ll_B K\sqrt{nL}\qquad(1\le m\le K).
```
For $`a_m>0`$ take $`a_m`$ full $`m`$-cycles of roots of unity. For $`a_m<0`$ take $`-a_m`$ copies of the roots in the $`m(\lfloor K/m\rfloor+1)`$-cycle after deleting its $`m`$-cycle. Each deletion is an actual cyclotomic quotient. The larger cycle has zero moments through $`K`$, hence the power sums of the combined multiset are exactly $`\sum_{m\mid j}ma_m=s_j`$ there. Its degree $`D`$ satisfies
```math
 D\le\sum_{m=1}^K\lambda^m+O_B(K^2(1+\log(2K))\sqrt{nL})
   =\frac{\lambda^K-1}{\delta}+o_B(n).
```
Indeed each positive multiplicity costs $`ma_m`$, whereas the negative contributions cost at most $`(K/m)|ma_m|`$, with $`|ma_m|\le |ma_m-\lambda^m|`$ in that case.

Under the first hypothesis the unused degree $`R=2n-D`$ is at least $`\epsilon n/2`$ for large $`n`$. Reserve a full odd prime cycle of length $`q`$ between $`R/8`$ and $`R/3`$ by Bertrand's postulate. It leaves all prescribed moments unchanged. If the multiplicity at $`-1`$ is odd, add one even cycle of length in $`(K,K+2]`$ to make it even. Fill the remaining degree by one odd cycle if it is odd and by two odd cycles if it is even, all longer than $`K`$. This is possible since the remaining degree is $`\gg_\epsilon n`$ and $`K=O(L^4)`$. The final degree is even, and all nonreal roots occur in inverse pairs, hence the multiplicity at $`1`$ is even as well. Newton's identities give equality of the first $`K`$ coefficients below the monic leading coefficient, including every intermediate zero.

Pair off the roots to form $`n`$ traces. A primitive $`m`$th-root orbit for $`m>2`$ becomes one copy of all embeddings of $`\mathbb Q(\zeta_m+\zeta_m^{-1})`$. The endpoints give rational factors. Call the resulting degree-$`n`$ product algebra $`A`$ and its trace element $`v`$. In its maximal order, any rational polynomial $`P(v)`$ of degree less than $`(q-1)/2`$ is integral only if its coefficients are integers. Indeed this holds in the reserved $`q`$ component because $`\mathbb Z[\zeta_q+\zeta_q^{-1}]`$ is the full real cyclotomic order. To see the latter directly, write $`u=\zeta_q+\zeta_q^{-1}`$. The full order $`\mathbb Z[\zeta_q]`$ is $`\mathbb Z[u]+\zeta_q\mathbb Z[u]`$ by the reciprocal quadratic, and conjugation fixes only the first summand. The first $`(q-1)/2`$ powers of $`u`$ are therefore an integral basis. In the Salem field, native denominator saturation gives precisely the same integrality assertion through $`\lfloor K/2\rfloor`$ since $`K=O(L^4)`$. The ordinary algebra traces agree on constants (both degrees are $`n`$) and on $`C_j`$ through $`K`$. Applying that agreement to products proves the asserted lattice isometry and the shifted identities. [Native denominator saturation](denominators-and-short-vectors-in-the-first-powers-of-a-reciprocal-trace.md).

For instance, along a hypothetical Salem sequence tending to one, the power norms from the initial window $`j\le(1/2-o(1))\log(n\delta)/H`$ can all be reproduced by actual algebraic integers in a single compact product with this trace form. A method that uses only this truncated form, together with integrality of the rational power span, cannot distinguish them. Distinct native field embeddings and irreducibility supply additional information.

If $`\lambda^K=o(n\delta)`$, then $`D=o(n)`$ and one field can account for a fraction tending to one of the compact algebra's degree. Choose the reserved $`q`$ as the largest prime below $`R-10K-20`$. The prime number theorem gives $`q=(2-o(1))n`$. The remaining degree still exceeds the needs of the parity adjustments. The primitive $`q`$th-root traces alone now give a field factor of degree $`(q-1)/2=(1-o(1))n`$. [Prime number theorem](https://dlmf.nist.gov/25.16#i).

## The positive-measure cutoff

It suffices to consider $`KH\le2L`$ since feasibility is monotone in $`K`$ and a first crossing of the upper threshold has $`KH\le2L`$. Let $`T`$ be the $`(K+1)`$-square real Toeplitz matrix with diagonal $`2n`$ and off-diagonal entries $`s_{|i-j|}`$, indexed from zero. Write $`u_i=\lambda^i`$ and $`v_i=\lambda^{-i}`$. The compact conjugates contribute $`2n-2`$ on the diagonal and $`O(\sqrt{nL})`$ on each off-diagonal. The exterior pair contributes exactly $`uv^{\mathsf T}+vu^{\mathsf T}`$, including its diagonal of two. The resulting bound in operator norm gives
```math
 \lambda_{\min}(T)=2n-2+(K+1)
   -\frac{\sinh((K+1)H)}{\sinh H}+O(K\sqrt{nL}).
```
Here the smaller eigenvalue of the rank-two term is $`u\cdot v-\|u\|\|v\|`$. The error is $`o(n)`$ uniformly. The hyperbolic quotient is $`(\lambda^K-\lambda^{-K-2})/(1-\lambda^{-2})`$, whose decaying term is $`O(1/\delta)=O(L^3)`$.

Circle moments require $`T\succeq0`$. Conversely a positive semidefinite Toeplitz matrix is the Gram matrix of vectors $`v_0,\ldots,v_K`$. On the span of the first $`K`$ vectors, the shift $`v_j\mapsto v_{j+1}`$ is a well-defined isometry by equality of the shifted Gram matrices. Extend it to a unitary on their joint span. Its spectral measure at $`v_0`$ has the prescribed moments and total mass $`2n`$. Conjugation averaging gives an inversion-symmetric measure. This proves both thresholds for positive measures. Multiplicities of cyclotomic factors are subject to extra integral constraints, leaving a factor of at most $`1+\lambda^{-1}`$ between the two sufficient mass scales before rounding the integer time.

## An integral test in the original Salem field

The same transition can be detected without constructing a comparison algebra. For $`m\ge1`$ define integral monic polynomials $`U_{j-1}`$ by
```math
 U_{j-1}(z+z^{-1})=\frac{z^j-z^{-j}}{z-z^{-1}}\qquad(1\le j\le m).
```
On polynomials of degree below $`m`$, consider the rational quadratic form $`P\mapsto\mathrm{Tr}_{\mathbb Q(t)/\mathbb Q}((4-t^2)P(t)^2)`$. In the indicated basis its matrix has entries $`s_{|i-j|}-s_{i+j}`$, with $`s_0=2n`$. Each compact place contributes a positive semidefinite matrix. At the single expanding place the contribution is $`-ww^{\mathsf T}`$, where $`w_j=\lambda^j-\lambda^{-j}`$. The compact matrix is $`(2n-2)I+O(m\sqrt{nL})`$ in operator norm for $`2mH\le2L`$. This follows entrywise from the compact power-sum estimate, including the exact compact diagonal before subtraction of the $`2j`$th moment. Hence
```math
 \lambda_{\min}=2n-2-\sum_{j=1}^m(\lambda^j-\lambda^{-j})^2+O(m\sqrt{nL})
       =2n-\frac{\lambda^{2m}}{1-\lambda^{-2}}+o(n).
```
The discarded geometric and constant terms are $`O(m+1/\delta)`$. In particular the first degree range supporting a negative direction in the native integral polynomial lattice has $`2mH=\log(n\delta)+O_B(1)`$. A negative real direction gives a rational and hence integral one by strict inequality.

There is a witness with coefficients zero or one in this basis. Let $`a=\lceil1/\delta\rceil`$. At the first $`m`$ such that $`\lambda^{2m}\ge16n\delta`$, take $`P=\sum_{j=m-a+1}^m U_{j-1}`$. For large $`n`$ one has $`m\ge a`$ and $`2mH\le2L`$. Its compact contribution is at most $`(2n+o(n))a`$. At the expanding place,
```math
 \sum_{j=m-a+1}^m(\lambda^j-\lambda^{-j})
 \ \ge\ \frac{\lambda^m}{\delta}(1-e^{-1}-o(1)).
```
Indeed $`\lambda^{-a}\le e^{-1}`$, and $`\lambda^{a}`$ is bounded in terms of $`B`$ since $`H/\delta`$ is bounded there. As $`a\le 2/\delta`$ and $`16(1-e^{-1})^2>4`$, the squared expanding term exceeds the compact contribution, giving a strictly negative integer trace. The Laurent expression is particularly short:
```math
 (z-z^{-1})P(z+z^{-1})
 = z^{-m}\frac{(z^a-1)(z^{2m-a+1}-1)}{z-1}.
```
Thus a rectangular sum of consecutive native sine polynomials detects the escape at the leading optimal time. It gives a test on a given field; obtaining a degree-independent lower bound for $`H`$ would require an upper bound of order $`\log n`$ on that testing time.

There is also an exact support tradeoff. For $`1\le r\le m`$, minimize the Rayleigh quotient over real coefficient vectors of norm one supported on at most $`r`$ sine polynomials. Its value is
```math
 2n-\lambda^{2m}\frac{1-\lambda^{-2r}}{1-\lambda^{-2}}
     +O(r\sqrt{nL}+r),\qquad 2mH\le2L .
```
On each support the compact error in operator norm is $`O(r\sqrt{nL})`$. The largest squared norm of the restricted exterior vector is attained at the last $`r`$ indices because its entries increase strictly. Summing their squares gives the display. Rational directions are dense on each support, so the same infimum holds for rays through integral vectors. In particular if $`\lambda^{2m}=O(n\delta)`$, every polynomial giving a strictly negative trace must use $`\gg1/\delta`$ sine coefficients, since the exterior mass is at most $`r\lambda^{2m}`$ and the compact error is $`o(n)`$. The binary witness above attains this order. Along any sequence tending to one the number of required coefficients therefore diverges on this earliest time scale.

The [exact PARI/GP replay](verify_cyclotomic_trace_lattice_prefix.gp) constructs degree-matched products, verifies the endpoint multiplicities and Newton sums, and compares trace Gram determinants and a negative Toeplitz certificate on Salem examples.
