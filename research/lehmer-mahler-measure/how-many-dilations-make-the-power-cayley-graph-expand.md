# How many dilations make the power Cayley graph expand?

Take a list $`g=(g_1,\ldots,g_n)`$ in $`\mathbb F_p`$. Let $`S(g)`$ be the set of its binary subset sums, with $`Y(g)=|S(g)|`$. The symmetric additive Cayley walk chooses a site and a sign independently and uniformly, then adds $`\pm g_i`$. For a scalar $`c\ne0`$ the dilated list has jumps $`\pm c g_i`$. In a union of $`k`$ lists we first choose a list uniformly, then use its walk. The normalized Laplacian gap is the minimum over nonzero additive characters of their average $`1-\cos`$ defect.

Fix $`C,\delta>0`$ and a positive integer $`k`$. At **every** sufficiently large prime take any $`k`$ lists $`g^{(j)}`$ of lengths $`1\le n_j\le C\ln p`$ and binary support sizes $`Y_j`$. If
```math
                           \prod_{j=1}^k Y_j\ge p^{1+\delta},           \tag{1}
```
then a fraction $`1-O(p^{-\delta/2})`$ of all nonzero dilation tuples gives gap at least $`c(C,k,\delta)>0`$. We can prescribe the first scale to be one. For at most $`p`$ different choices of the input lists, one tuple works simultaneously if each product is at least $`p^{2+\delta}`$. These are sufficient product thresholds. The converse below concerns the existence of a positive binary growth exponent.

## Counting characters with small angles from the actual support

Let $`\|t\|`$ denote the distance to the nearest integer. For every list, every $`0\le\eta\le1/4`$ and $`r=\min(n,\lceil2\pi\mathrm e\,n\sqrt\eta\rceil)`$,
```math
 \left|\left\{h\in\mathbb F_p:\frac1n\sum_{i=1}^n\|h g_i/p\|^2\le\eta\right\}\right|
 \le \frac{4p}{3Y(g)}\sum_{j=0}^r\binom nj .                           \tag{2}
```
Retain one bit vector $`b(s)`$ representing each $`s\in S(g)`$. In the Hilbert space with uniform probability on these $`Y(g)`$ points take $`f_h(s)=e^{2\pi i h s/p}`$. For any subspace $`V`$ with orthogonal projection $`\Pi_V`$, character orthogonality, summed over an orthonormal basis of $`V`$, gives the exact identity
```math
                         \sum_h\|\Pi_V f_h\|_2^2=\frac{p}{Y(g)}\dim V.
```
For a character counted in (2), write $`\phi_i`$ for the centered representative of $`h g_i/p`$ modulo one. By Cauchy–Schwarz, the real phase $`u=2\pi\sum_i(b_i(s)-1/2)\phi_i`$ satisfies $`|u|\le\pi n\sqrt\eta`$ on every retained point. Up to a constant of modulus one, $`f_h(s)=e^{iu}`$. Its degree-$`r`$ Taylor polynomial in $`u`$ has error at most $`|u|^{r+1}/(r+1)!\le 1/2`$ when $`r<n`$, by the real integral remainder. On the bit cube, every polynomial of degree at most $`r`$ belongs to the span of $`\prod_{i\in I} b_i`$ for $`|I|\le r`$. If $`r=n`$ that span contains every function on the representatives exactly. Thus a single subspace of dimension at most the binomial sum approximates all the indicated unit vectors within $`1/2`$ in norm. Each contributes at least $`3/4`$ in the frame identity, giving (2).

For sufficiently small $`\eta`$ the logarithm of the binomial sum is at most $`A n\sqrt\eta\ln(2/\eta)+O(\ln(2n))`$ with absolute constants, by the binomial entropy bound and rounding the degree up by one. Let $`B_j`$ be the nonzero characters in (2) for list $`j`$. Take independent uniform nonzero $`c_j`$. The expected number of nonzero $`h`$ with $`c_j h\in B_j`$ for every $`j`$ equals
```math
                    (p-1)\prod_{j=1}^k\frac{|B_j|}{p-1}.              \tag{3}
```
Under (1) it is $`O(p^{-\delta/2})`$ after choosing $`\eta>0`$ small in terms of $`C,k,\delta`$ and then taking $`p`$ large. In the absence of such a character every nonzero mode has some list with mean squared angle exceeding $`\eta`$. Since $`1-\cos(2\pi t)\ge8\|t\|^2`$, the gap is at least $`8\eta/k`$. With the stronger product threshold replace the probability bound by $`O(p^{-1-\delta/2})`$ and sum it over the input families. Dividing all the scales by $`c_1`$ simply permutes the nonzero characters and preserves the uniform law on the remaining relative scales.

The same dilations ordinarily reach almost all residues with the binary choices themselves. If $`\nu`$ is the convolution of the uniform measures on the $`c_j S(g^{(j)})`$, Fourier orthogonality and independence give
```math
 \mathbb E\!\sum_{h\ne0}|\widehat\nu(h)|^2
 =(p-1)\prod_{j=1}^k \frac{p/Y_j-1}{p-1}.                             \tag{4}
```
Here $`\widehat\nu(h)=\sum_z \nu(z)e^{2\pi ihz/p}`$. By Parseval the missing fraction is at most the sum on the left before taking expectation. Under (1), its expectation is $`O(p^{-\delta})`$. Thus except on a fraction $`O(p^{-\delta/2})`$ the graphs above both have the stated gap and reach at least $`(1-p^{-\delta/2})p`$ residues by one binary sum from each list.

## A finite converse using wider digits

For $`Q=2^s`$ with $`s\ge1`$ suppose $`(\prod_jY_j)^s\le p/2`$. Whatever the dilations, the union has gap at most $`2(1-\cos(\pi/(Q+1)))`$, even with arbitrary symmetric weights on individual jumps. Indeed the endpoints of the $`Q`$-digit sums on the union form a set of size at most $`(\prod_jY_j)^s`$ by splitting each coefficient into $`s`$ binary places. Give the digits independent probabilities proportional to $`\sin^2(\pi(m+1)/(Q+1))`$ for $`0\le m<Q`$ and let $`\nu`$ denote the endpoint law. The normalized Dirichlet energy of the square root of a single digit law under its unit jump equals $`1-\cos(\pi/(Q+1))`$, by the sine eigenvector of the interval. Pushing forward two translated inputs to their endpoints increases the overlap $`\sum_z\sqrt{\nu(z)\nu'(z)}`$ by Cauchy–Schwarz on each fiber. Consequently every jump has energy at most this same bound at $`\sqrt\nu`$. Subtracting the mean preserves energy and leaves squared norm at least $`1-|\mathrm{supp}\,\nu|/p\ge1/2`$. The Rayleigh quotient gives the assertion.

In particular, fix $`C>0`$, take $`n=\lceil C\ln p\rceil`$ and use the actual list $`1,x,\ldots,x^{n-1}`$. On any family of primes and multipliers, a uniform lower bound $`\ln Y_n(x)\ge u\ln p`$ for some fixed $`u>0`$ is equivalent, for all sufficiently large primes in the family, to the existence of a fixed $`k`$ and a fixed positive gap for a union of $`k`$ dilates of each list. In the forward direction any $`k`$ with $`ku>1`$ suffices. With $`ku>2`$ the same scales per prime work for all the specified multipliers at that prime. Conversely choose fixed $`s`$ such that the finite upper bound on the gap lies below the asserted positive gap. Then $`Y_n(x)^{ks}>p/2`$, which gives a uniform positive exponent. These scalars are taken in $`\mathbb F_p^\times`$ and can depend on the prime. Requiring them to be particular powers of $`x`$ would impose an additional condition. [An example with an exact minimum of three dilated lists](when-every-bounded-power-test-has-the-same-binary-growth.md)

## An absolute gap for geometric lists at every prime

For every fixed $`C,\kappa>0`$, every sufficiently large prime admits a single set of $`k`$ nonzero scales, allowing repetitions, such that the union of the dilated length-$`n=\lceil C\ln p\rceil`$ windows has gap at least $`1/64`$ simultaneously at **every** multiplier of order at least $`\kappa n`$, where
```math
              k\ll_{C,\kappa} F(n),\qquad
              F(n)=\left(\frac{\ln(4+n)}{\ln\ln(4+n)}\right)^3 .        \tag{5}
```
For order at least $`p^\gamma`$ with fixed $`\gamma>0`$, there is also one common list of $`k\ll_{C,\gamma}F(n)`$ integer starting exponents: the copies at each $`x`$ may then be taken as consecutive windows on its own multiplicative orbit.

Put $`m=\lfloor\min(1/2,\kappa/2)n\rfloor`$. The every-prime dissociation bound in logarithmic width supplies a set $`D\subseteq\{0,\ldots,m-1\}`$ of $`b\gg_{C,\kappa}n/F(n)`$ sites with all binary sums distinct. Its hypotheses hold since $`m\le\mathrm{ord}_p(x)`$ and $`m\le(C+1)\ln p`$. [Dissociation rank at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

Write $`d_i(h)=1-\cos(2\pi h x^i/p)`$ and call $`h`$ bad if $`\sum_{i<n}d_i(h)\le n/32`$. For such an $`h`$, averaging $`\sum_{i\in D}d_{i+j}(h)`$ over $`0\le j\le n-m`$ gives at most $`b/16`$, by summing first over the sites in $`D`$. For at least half the shifts the sum is at most $`b/8`$. For each fixed shift consider the nonnegative product
```math
 R_j(h)=\prod_{i\in D}\left(1+\tfrac12\cos(2\pi h x^{i+j}/p)\right).
```
Its mean over $`\mathbb F_p`$ is one: by dissociation the only signed selection of these jumps summing to zero is empty. On the indicated shifts $`R_j(h)\ge e^{c_1b}`$, where $`c_1=\ln(3/2)-(\ln3)/16>0`$, by $`\ln(1-z/3)\ge-z(\ln3)/2`$ for $`0\le z\le2`$. Double counting gives at most $`2p e^{-c_1b}`$ bad characters. For each nonzero $`h`$ the chance that at least half of $`k`$ independent uniform scales send it to bad characters is at most $`2^k(4e^{-c_1b})^{k/2}`$ for large $`p`$. Take $`k`$ a sufficiently large constant times $`\ln p`$ divided by the uniform lower bound on $`b`$. A union bound over the fewer than $`p^2`$ pairs $`(x,h)`$ proves (5).

For the orbit assertion, write $`G=\langle x\rangle`$. The subgroup exponential-sum theorem gives $`|\mathbb E_{z\in hG}e^{2\pi i a z/p}|\le p^{-\sigma}`$ for $`a,h\ne0`$, with $`\sigma=\sigma(\gamma)>0`$, at every large prime where $`|G|\ge p^\gamma`$. Retain $`b'=\min(b,\lfloor\sigma\ln p/(2\ln(3/2))\rfloor)`$ sites. The Fourier expansion of their product has constant coefficient one and total absolute coefficient mass at most $`(3/2)^{b'}`$. Its mean on every nonzero coset $`hG`$ is therefore at most two, for every shift. The same double count bounds the bad fraction on each coset by $`4e^{-c_1b'}`$. For uniform exponents $`t_j\in\mathbb Z/(p-1)\mathbb Z`$, the residues $`h x^{t_j}`$ are independent uniform samples from that coset. Here we may use $`m=\lfloor n/2\rfloor`$ and $`b'\gg_{C,\gamma}n/F(n)`$. The same binomial estimate and union bound prove the claim for common starting exponents. [Bourgain, Glibichuk and Konyagin, subgroup exponential sums](https://doi.org/10.1112/S0024610706022721)
