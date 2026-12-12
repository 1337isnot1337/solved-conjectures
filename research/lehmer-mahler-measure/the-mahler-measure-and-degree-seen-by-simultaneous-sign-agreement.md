# The Mahler measure and degree seen by simultaneous sign agreement

Let $`L=\ln p`$, $`n=\lceil\log_2p\rceil`$ and $`x\in\mathbb F_p^\times`$ with $`\varphi(\mathop{\mathrm{ord}}_p x)\ge c_0 n`$ for fixed $`c_0>0`$. For $`h\in\mathbb F_p`$ write $`Z(h)`$ for the length-$`n`$ word recording which half of the circle contains $`hx^i/p`$, $`0\le i\lt n`$. Use the same convention at zero throughout. For an integer $`2\le K<p`$ and a law $`\nu`$ of starting frequencies, put
```math
 s_\nu(x,K)=-\ln\Pr_\nu\{Z(h)=Z(2h)=\cdots=Z(Kh)\}.
```
A probability of zero gives cost $`+\infty`$. Let $`\mathcal P_x`$ contain all monic irreducible integer polynomials $`P`$ with constant coefficient $`\pm1`$, with nontorsion roots, and satisfying $`P(x)=0\bmod p`$. Write $`H(P)=\ln M(P)`$ for logarithmic Mahler measure and $`d(P)=\deg P`$.

Suppose $`\ln n=o(\ln K)`$ and $`\ln K=o(n)`$. At **every prime**, with $`U`$ uniform on the field,
```math
 s_U(x,K)=\min\left\{L,\ \inf_{P\in\mathcal P_x}
                    \big[nH(P)+d(P)\ln K\big]\right\}+o(n).                \tag{1}
```
The infimum of the empty set is infinite. More generally, if every nonconstant additive Fourier coefficient of $`\nu`$ has modulus at most $`p^{-\eta}`$ for fixed $`0<\eta\le1`$, then
```math
 \min(s_\nu(x,K),\eta L)=\min\left\{\eta L,\ \inf_{P\in\mathcal P_x}
                    \big[nH(P)+d(P)\ln K\big]\right\}+o(n).                \tag{2}
```
The errors are uniform in the mark and seed law along the stated scale limits. In particular (2) applies on each multiplicative coset and every segment of at least $`p^\gamma`$ distinct consecutive powers there, for an exponent $`\eta=\eta(\gamma)>0`$. [Multiplicative interval estimate](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

## How a marked unit supplies agreeing starts

Put $`B(\delta)=\{h:\|hx^i/p\|_{\mathbb R/\mathbb Z}\le\delta,\ 0\le i\lt n\}`$. The event being measured is exactly $`B(1/(2K))`$. For a nonzero centered phase of magnitude $`u<1/2`$, agreement of its first $`j-1`$ multiples requires $`u<1/(2(j-1))`$ by induction. Then $`ju<1`$, and the next sign agrees precisely when $`ju<1/2`$. An odd prime and $`K<p`$ exclude the half-integer endpoint. The zero seed always agrees.

Fix $`P\in\mathcal P_x`$ of degree $`d\le n`$, with roots $`\alpha_1,\ldots,\alpha_d`$. Consider real sequences of the form $`z_i=\sum_j u_j\alpha_j^i`$, pairing conjugate coordinates. Impose $`|u_j|\le [8dK\max(1,|\alpha_j|)^{n-1}]^{-1}`$. Then $`|z_i|\le1/(8K)`$ for all $`i<n`$. The body of first $`d`$ coordinates has real volume at least $`(c/(dK))^d e^{-nH(P)}`$ with absolute $`c>0`$. Indeed the determinant of the Vandermonde matrix has modulus $`|\mathop{\mathrm{disc}}P|^{1/2}\ge1`$; passing to real and imaginary parts in a complex pair changes the factor by an absolute constant per pair.

The lattice $`\mathbb Z^d+p^{-1}(1,x,\ldots,x^{d-1})\mathbb Z`$ has covolume $`1/p`$, using any integer lifts of the powers. Some translate of the body contains at least $`p`$ times its volume in lattice points, by averaging on a fundamental domain. Subtract one of these points from all the others, including itself. The resulting initial vectors are distinct modulo $`\mathbb Z^d`$ because their coordinates and pairwise differences have magnitude less than one. Each extends by the monic recurrence for $`P`$ to a trajectory congruent to $`hx^i/p`$ modulo one. The differences have all $`n`$ coordinates bounded by $`1/(4K)`$. Thus for $`A=B(1/(4K))`$,
```math
                 |A|/p\ \ge\ (c/(dK))^d e^{-nH(P)}.                      \tag{3}
```
The differences of $`A`$ lie in $`B(1/(2K))`$. Its normalized overlap function $`|A\cap(A+h)|/|A|`$ has mean $`|A|/p`$ and nonnegative Fourier coefficients of sum one, so the $`\nu`$-mass of the agreement event is at least the right side of (3) minus the Fourier bias. This proof of (3) uses the finite source directly even when $`P`$ has neutral conjugates.

## Recovering a source below the counting threshold

For this direction only $`K\to\infty`$ and $`\ln K=o(n)`$ are needed. Write $`s=s_\nu(x,K)`$ and suppose $`s\le(\eta-\epsilon)L`$ for some fixed $`\epsilon>0`$; for uniform seeds take $`\eta=1`$. Give an integer digit probability proportional to $`e^{-j^2/(2\sigma^2)}`$, with normalizer $`D_\sigma`$. Its circle characteristic function is positive and at a phase of angle $`\theta\in[-\pi,\pi]`$ is at least $`e^{-\sigma^2\theta^2/2}`$, by Poisson summation and pairing opposite dual indices. For $`t\le n`$, the product of these functions over the first $`t`$ powers is at least $`e^{-O(n\sigma^2/K^2)}`$ on the agreement event. Its Fourier coefficients are endpoint probabilities and sum to one. Its uniform mean is the Gaussian probability $`R_{t,\sigma}`$ of a zero endpoint. Consequently at every $`\sigma\le \sigma_0=K/\sqrt{\ln K}`$,
```math
            R_{t,\sigma}\ \ge\ e^{-s-O(n/\ln K)}-p^{-\eta},
            \qquad -\ln R_{t,\sigma}\le s+o(n).                           \tag{4}
```

Take $`w=\ln(c_\epsilon\sigma_0)`$ with $`c_\epsilon>0`$ a sufficiently small constant. Set $`b=\lfloor L/w\rfloor=o(n)`$ and $`m=n-b-2`$. At each width $`m\le t\le n-1`$, take the integer evaluation kernel $`L_t`$ of determinant $`p`$. Minimize $`\ln\det M-w\mathop{\mathrm{rank}}M`$ over primitive sublattices of $`L_t`$, choosing a largest-rank minimizer, and write $`V_t`$ for its span. If the codimension is zero, then every sublattice of $`e^w L_t^*`$ has determinant at least one by the quotient bound for the minimizer. Poisson summation gives
```math
 R_{t,\sigma_0}
 \le p^{-1}\sum_{v\in L_t^*} e^{-2\pi^2\sigma_0^2\|v\|^2}
 \le p^{-1}(1-e^{-c\sigma_0^2e^{-2w}})^{-t}.
```
The first inequality uses $`D_{\sigma_0}\ge\sqrt{2\pi}\sigma_0`$; the second is the stable-lattice Gaussian bound with absolute $`c>0`$. Choose $`c_\epsilon`$ so the last factor is at most $`e^{\epsilon L/3}`$. This contradicts (4). [Gaussian bound on a stable dual lattice](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md#a-lattice-cutoff-from-the-measured-rank)

The positive codimensions are nonincreasing and at most $`b`$. Indeed padding and multiplication by $`T`$ map each low space into the next, and every nonzero rank-$`j`$ sublattice in the orthogonal projection of $`L_t`$ off $`V_t`$ has determinant greater than $`e^{wj}`$. At two equal successive codimensions, $`V_t`$ consists of the multiples of a primitive polynomial $`D`$ in that space and $`D(x)=0`$. Choose an irreducible factor $`F`$ vanishing at $`x`$. Its degree $`d`$ is at most $`b`$. Locating the equal pair **before width $`n`$** allows (4) to be used on every required prefix. [Consecutive codimensions and the marked factor](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

At $`\sigma=\sigma_0/\sqrt{\ln(2+\ln K)}`$, the centered Gaussian comparison for this source gives
```math
 d\ln D_\sigma+(t-d)\ln(D_\sigma/D_{\sigma/M(F)})
 \le -\ln R_{t,\sigma}-b\ln(1-e^{-c'e^{2w}/\sigma^2})
 \le s+o(n).                                                              \tag{5}
```
To obtain the first inequality, sum over the orthogonal projection, whose Gaussian mass is bounded by the stable-lattice estimate after scaling by $`e^{-w}`$. Shifting a Gaussian on the kernel can only decrease its mass. Every polynomial in this kernel is a multiple of $`F`$; reflecting its interior roots gives a triangular coefficient map with diagonal of modulus $`M(F)`$. The centered sum is therefore at most $`D_{\sigma/M(F)}^{t-d}`$. The projected error is $`o(n)`$ since $`e^w/\sigma\to\infty`$. [Reflected Gaussian estimate, formula (5)](what-an-almost-invariant-vector-costs-in-degree-and-mahler-measure.md#a-gaussian-digit-test-retaining-both-degree-and-measure)

Here $`t=n-o(n)`$, $`d=o(n)`$ and $`\sigma\to\infty`$. Since $`D_z\asymp1+z`$, (5) first gives $`M(F)=O(1)`$. Poisson summation then gives $`\ln(D_\sigma/D_{\sigma/M(F)})=\ln M(F)+o(1)`$ uniformly in the resulting range. Also $`d\ln D_\sigma\ge d\ln K-o(n)`$ because $`d\le L/w`$ and $`\ln\sigma\sim\ln K`$. We have proved
```math
                 n\ln M(F)+d\ln K\le s+o(n).                              \tag{6}
```
In particular $`\ln M(F)\le(1-\epsilon+o(1))\ln2`$. The leading and constant coefficients are nonzero integers bounded by $`M(F)<2`$, so $`F`$ can be taken monic with unit constant term. It is nontorsion because a marked cyclotomic polynomial has degree at least $`\varphi(\mathop{\mathrm{ord}}_p x)`$.

To finish (1)–(2), a candidate below either threshold has $`d\le L/\ln K`$, so the $`O(d\ln(2d))`$ cost in (3) is $`o(n)`$ under $`\ln n=o(\ln K)`$. If its budget lies below $`(\eta-\epsilon)L`$, the bias subtraction in (3) costs $`o(1)`$ in the logarithm. Conversely (6) supplies a candidate whenever the observed cost is below that threshold. The remaining band costs at most $`\epsilon L+o(n)`$ after clipping; let $`\epsilon\downarrow0`$. Uniform seeds have $`s_U\le L`$ because zero always agrees.

## Reading the optimal Mahler gap

Let $`H_*`$ be the infimum of logarithmic Mahler measures of all nontorsion algebraic units. Fix $`0<\gamma<1/2`$. For any prescribed integer sequence $`K=K(p)\to\infty`$ with $`\ln K=o(n)`$, put $`a_p=n^{-1}\min_{\mathop{\mathrm{ord}}_p(x)\ge p^\gamma}s_U(x,K)`$. Then
```math
 \liminf_{p\to\infty}a_p=H_*=
 \inf\{\lambda:\ \{p:a_p<\lambda\}\text{ has positive lower prime density}\}.       \tag{7}
```
All primes here are odd, and lower density is relative to the primes. The agreement probability is measured over all starting frequencies in (7). The plastic unit, the real root of $`T^3-T-1`$, has log measure below $`\ln2`$ (the two other roots are complex of modulus less than one). If $`a_p`$ were below $`H_*`$ by a fixed positive amount infinitely often, the uniform-seed inverse (6) would supply a unit of smaller measure.

For $`\lambda>H_*`$, choose one fixed nontorsion unit of log measure $`H<\lambda`$. A positive density of primes split completely in its splitting field. If a reduced root has order at most $`(2X)^\gamma`$ on $`X<p\le2X`$, then $`p`$ divides one of the nonzero norms of $`\alpha^j-1`$ with $`j\le(2X)^\gamma`$. Their total log size is $`O_\alpha(X^{2\gamma})`$, so these exclusions have dyadic relative density tending to zero. At the surviving split primes (3) gives $`a_p\le H+o(1)<\lambda`$, since the degree is fixed and $`\ln K=o(n)`$. This proves (7) even for arbitrarily slowly diverging $`K`$. A fixed positive lower bound on $`a_p`$ in the limit is precisely Lehmer's conjecture. [Fixed-unit reduction and order argument](https://arxiv.org/pdf/1810.13363#page=4)

## An elementary error bound when the precision is at least polynomial

There is a direct count with a uniform error
```math
 O\!\left(1+\frac{L}{\ln K}\ln\!\left(2+\frac{L}{\ln K}\right)\right)                 \tag{8}
```
in (1) and (2) whenever $`K\ge n^4`$ and $`\ln K=o(n)`$. It uses a rational recurrence common to all the surviving trajectories, which may be reducible. Put $`m=\lceil2L/\ln K\rceil`$ and $`A=\lfloor K/(2m)\rfloor`$. As $`(A+1)^m>p`$, two words with these first $`m`$ sites and digits from zero through $`A`$ have equal endpoints. Their trimmed difference gives a host $`F`$ of degree below $`m`$, with nonzero endpoints and coefficient one-norm at most $`K`$. The centered integers of every surviving seed obey $`F`$ at every available shift: the resulting sum is divisible by $`p`$ and has magnitude at most $`p/2`$. They therefore extend to bilateral rational sequences.

Suppose a nonzero seed survives. Let $`D`$ be the primitive least common multiple of the minimal polynomials of the shift on these individual sequences. Put $`r=\deg D<m`$. At most $`r`$ sequences suffice to obtain the same least common multiple: for each irreducible factor select a sequence attaining its highest multiplicity. An integer combination of the selected sequences with weights in $`[0,2r+2]`$ has minimal recurrence exactly $`D`$. Indeed for each distinct irreducible $`J\mid D`$, the combinations killed by $`D/J`$ lie in a proper rational linear subspace of the weight space. Each such subspace excludes at most a fraction $`1/(2r+3)`$ of the grid. This combination has its first $`n`$ entries bounded by $`B=2r(r+1)p/K`$, and modulo $`p`$ they lie on the geometric line generated by $`x`$. The recurrence-pencil determinant bound gives
```math
                   M(D)^{n-2r+1}\le p(2\sqrt r\,B/p)^r .
```
The bound also holds if the combined sequence reduces to zero: every mixed minor still has rank at most one modulo $`p`$. For $`K\ge n^4`$ and large $`n`$ we have $`2\sqrt r B/p<1/4`$, so $`n\ln2\ge L`$ forces $`M(D)<2`$. Hence $`D`$ is monic up to sign and has unit constant term. It vanishes at $`x`$ by applying it to any of the original nonzero seeds. [Recurrence-pencil bound, formula (2)](recovering-a-common-integer-recurrence-from-one-narrow-orbit.md#one-survivor-supplies-the-polynomial)

For $`t\ge r`$ let $`C_t`$ be the symmetric convex body of initial real $`r`$-vectors whose first $`t`$ terms under this recurrence all have magnitude at most $`1/(2K)`$. Use the lattice $`\Lambda=\mathbb Z^r+p^{-1}(1,x,\ldots,x^{r-1})\mathbb Z`$. At $`t=n-r+1`$, the body contains $`r`$ independent points of $`\Lambda`$: take the normalized initial vectors of all survivors and their shifts by $`0,\ldots,r-1`$. Their span is invariant under the companion shift by the recurrence $`D`$. A smaller span would have a characteristic polynomial of degree below $`r`$ annihilating every trajectory, contrary to the definition of $`D`$. The fundamental parallelepiped of the $`r`$ independent vectors can be centered in $`(r/2)C_t`$. The full lattice thus has covering radius at most $`r/2`$ in this norm, and admits a fundamental region there up to null sets. Counting its translates gives at most $`p(1+r/2)^r\mathop{\mathrm{vol}}(C_t)`$ lattice points in $`C_t`$.

Write $`S`$ for the real companion matrix and $`j=t-r`$. The first and last $`r`$ terms of a trajectory in $`C_t`$ give $`\|v\|_2^2+\|S^jv\|_2^2\le r/(2K^2)`$. The volume of this ellipsoid is at most $`(C/K)^r/\sqrt{\det(I+(S^j)^*S^j)}`$ with absolute $`C`$, using the Euclidean ball volume. The denominator is at least the product of the singular values of $`S^j`$ larger than one. This product is at least $`M(D)^j`$: the operator norm of each exterior power dominates its spectral radius, including when the recurrence has repeated roots. Every original start has an initial vector in $`C_t`$. Taking logarithms in the count, using $`j=n-2r+1`$ and $`M(D)<2`$, gives
```math
                   s_U\ge n\ln M(D)+r\ln K-O(r\ln(2r)).
```
Every marked irreducible factor of $`D`$ has degree at most $`r=o(n)`$ and is nontorsion under the order assumption. Its cost is at most the displayed main term. If only zero survives then $`s_U=L`$. For the opposite inequality (3) costs $`O(d\ln(2d))`$ in the logarithm at any candidate below $`L`$, where $`d\le L/\ln K`$. This proves (8) for uniform starts.

For the other seed laws put $`B=B(1/(2K))`$. The full-width lattice points $`\Lambda\cap C_n`$ correspond exactly to $`B`$: a trajectory from such an initial vector follows $`hx^i/p`$ modulo one by the monic marked recurrence, and the initial lifts are unique. In dimension $`r`$ one has $`|\Lambda\cap2C|\le4^r|\Lambda\cap C|`$ for a symmetric convex body. Within each class modulo $`4\Lambda`$, subtract one point and divide by four. It follows that $`|B+B|\le4^r|B|`$ and $`|B(1/(4K))|\ge4^{-r}|B|`$. These estimates hold with $`r=0`$ when $`B=\{0\}`$. The smaller set's autocorrelation gives the lower bound below. For the upper bound use $`|B|^{-1}\mathbf1_{B+B}*\mathbf1_{-B}`$ with counting convolution: this function majorizes $`\mathbf1_B`$, has mean $`|B+B|/p`$ and by Parseval and Cauchy–Schwarz has normalized Fourier coefficient one-norm at most $`\sqrt{|B+B|/|B|}`$. Consequently
```math
 4^{-r}|B|/p-p^{-\eta}\le\nu(B)\le4^r |B|/p+2^r p^{-\eta}.
```
Taking the maximum of each probability with $`p^{-\eta}`$ before its logarithm changes their comparison by at most $`O(1+r)`$. This proves the same explicit error (8) for (2).
