# When an exit delay first detects an integer recurrence

For a multiplier $`x\in\mathbb F_p^\times`$, record whether each point of the orbit of $`h`$ lies in $`I=[-1/5,1/5]\bmod1`$ after division by $`p`$. Put $`a=|I|=2/5`$. Write $`R(m)`$ for the fraction of starts with $`m`$ consecutive inside sites. Independent uniform phases would give $`R(m)=a^m`$. A relative error in the probability of even one prescribed word forces a short integer relation. At the first width admitting a native relation, its coefficients determine whether inside sites become more frequent, less frequent, or stay exactly as frequent as before.

There are actual high-order prime cycles on which all words through a growing width $`d`$ have their independent probabilities with uniform relative error tending to zero. At the next step, the conditional probability of staying inside jumps from $`2/5`$ to $`3/4`$ and stays there for $`d/2`$ steps. The first excess is exponentially small in absolute probability. It increases the number of exit gaps of length exactly $`d`$ by a factor tending to $`25/18`$.

## A relative error gives a polynomial at the same prime

Suppose the initial law of $`h`$ has all nontrivial additive character means bounded by $`\Delta`$. For example one can use $`\Delta=0`$ on the full field and $`\Delta=p^{-\delta_\gamma}`$ on every coset of every multiplier of order at least $`p^\gamma`$, for fixed $`\gamma>0`$ and large $`p`$. Given an inside/exit word of length $`m`$, let $`A`$ be its probability under independent phases and $`A_x`$ its probability under the given law at $`x`$. For $`M\ge m`$, the absence of a nonzero integral $`G`$ of degree below $`m`$, coefficient height at most $`M`$ and $`G(x)=0\bmod p`$ implies

```math
 |A_x/A-1|\le C m/M+\Delta m(C\ln(2M))^m.                                \tag{1}
```

In particular a relative error exceeding $`\eta\in(0,1)`$ gives a relation of height at most $`M=\lceil C' m/\eta\rceil`$ as soon as the second term is at most $`\eta/2`$. This tests a specified rare event using its own probability. An additive error in the whole block law need not resolve that event. [Coset character bound](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#from-all-starting-points-to-one-prescribed-orbit) · [Earlier total-variation estimate for half-circle words](how-much-history-a-predictor-of-prime-cycle-signs-needs.md)

For each of the two intervals use the degree-$`M`$ Selberg bounds $`G^-\le\mathbf1_I\le G^+`$ (with the appropriate interval at each site). The two means are its length plus or minus $`1/(M+1)`$. Each Fourier coefficient at $`j`$ has absolute value at most $`C/(1+|j|)`$, and $`G^+\ge0`$. The interval endpoints have zero Haar measure and are absent from the prime grid for $`p>5`$. The product of the majorants gives an upper bound. Subtracting from it the sum of $`(G_i^+-G_i^-)\prod_{j\ne i}G_j^+`$ gives a pointwise lower bound by telescoping. Under independent phases the two bounds differ from $`A`$ by at most $`C(m/M)A`$, since every marginal length is at least $`a`$. Every nonconstant Fourier term has frequency $`G(x)\ne0`$ by hypothesis. The sum of its absolute error over the products is at most $`\Delta(2m+1)(C\ln(2M))^m`$. Division by $`A\ge a^m`$ and enlargement of $`C`$ prove (1). [Selberg interval polynomials and their coefficients, Section 2.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/03E27C13381CFAF3DF87B2A69A84B07D/S0004972718001648a.pdf/the-error-term-in-the-sato-tate-theorem-of-birch.pdf#page=4)

## The first native relation determines every word of its width

Let $`P=\sum_{j=0}^d P_j T^j`$ be the minimal polynomial of a nontorsion algebraic unit $`\alpha`$. In its native phase process, take a uniform additive character of $`\mathbb Z[\alpha]`$ under Haar measure on its compact dual and evaluate at $`1,\alpha,\ldots`$. Through width $`d`$ these are independent uniform phases, since the first $`d`$ powers form an integral basis of the order. At width $`d+1`$ put $`J=\{j:P_j\ne0\}`$, $`w=|J|\ge3`$. Given a word, let $`e_J`$ count its exits in $`J`$ and let $`A_0`$ be the independent probability of its bits outside $`J`$. Its exact probability is

```math
 A+(-1)^{e_J}A_0 C(P),\qquad
 C(P)=2\sum_{h\ge1}\prod_{j\in J}\frac{\sin(2\pi h|P_j|/5)}{\pi h|P_j|}.
                                                                            \tag{2}
```

Indeed the only Fourier modes surviving the Haar integral are the integer multiples of the primitive vector of coefficients of $`P`$. On nonzero harmonics the exit indicator has the negative of the inside coefficient. To justify the expansion, convolve the indicators with Fejér kernels first. Every coordinate has uniform marginal, so the products converge in mean. The displayed sum converges absolutely and bounds the terms of the smoothed sums by a summable majorant.

If an active coefficient is divisible by five, $`C(P)=0`$. Otherwise put $`c_1=\prod_{j\in J}\sin(2\pi |P_j|/5)/(\pi |P_j|)`$. With $`\varphi=(1+\sqrt5)/2`$ one has

```math
 \left|C(P)/(2c_1)-1\right|\le\sum_{h\ge2}(\varphi/h)^w
 \le\varphi^3(\zeta(3)-1)<0.86.                                          \tag{3}
```

The two nonzero sine magnitudes at fifths have ratio $`\varphi`$. Hence the correction for the all-inside word is negative precisely when an odd number of active absolute coefficients are congruent to three or four modulo five. It is positive for every ternary minimal relation. For instance the irreducible $`T^2-3T+1`$ gives a deficit, while $`T^2-5T+1`$ gives exact independence at width three. At any fixed source the same probabilities are limits on every high-order coset along its reducing primes. Each fixed nonzero native Fourier frequency can disappear at only finitely many primes by its nonzero integer norm, so the character criterion gives Haar convergence.

## Independence beyond the degree at small measure

Write $`H=\ln M(P)`$. Fix $`m=d+s`$ with $`s\ge1`$ and put $`B=\sqrt{d/(64(m-1)H)}`$ and $`\kappa=\sin(2\pi/5)/(2\pi/5)<0.757`$. For every native inside/exit word of this length, if $`B>2s+1`$ then its probability $`A_P`$ satisfies

```math
                 |A_P/A-1|\le a^{-s}\kappa^{B-2s}.                       \tag{3a}
```

Consequently there are absolute $`c_1,c_2>0`$ such that every word through width $`d+\lfloor c_1/\sqrt H\rfloor`$ has relative error at most $`e^{-c_2/\sqrt H}`$ as $`H\to0`$. Thus along near-one units the first native relation can produce only a vanishing relative change, and this remains true for a diverging number of subsequent sites.

The integral Fourier relations are exactly the coefficient vectors of $`P\sum_{j<s}v_jT^j`$, $`v\in\mathbb Z^s`$. The coefficient correlation inequality gives $`H\ge[d/(64(m-1))](\|G\|_\infty/\|G\|_1)^2`$ for each such nonzero multiple $`G`$. Its support therefore has size at least $`B`$. In the linear map taking $`v`$ to the coefficients of the product, select a nonsingular set of $`s`$ rows. Deleting these rows leaves full rank since a nonzero rational vector in the remaining kernel could be scaled to an integer relation supported on at most $`s`$ sites. Select a second nonsingular set of $`s`$ rows there. [Coefficient correlation inequality for an arbitrary multiple, formula (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md)

The absolute Fourier coefficients of either interval, divided by its length, are bounded by $`b(0)=1`$ and $`b(j)=|\sin(2\pi j/5)|/(\pi a |j|)`$ for $`j\ne0`$. Then $`b(j)\le\kappa`$ away from zero and $`\sum_{j\in\mathbb Z}b(j)^2=1/a`$ by Parseval. For a nonzero relation at least $`B-2s`$ nonzero coefficients remain outside the two chosen row sets. Each of the two row maps embeds $`\mathbb Z^s`$ into $`\mathbb Z^s`$. Thus Cauchy–Schwarz bounds the sum of the products of the $`2s`$ retained factors by $`(\sum b(j)^2)^s`$. This gives (3a), justifying the indicator expansion by the same Fejér approximation as in (2). Applying the support bound to $`P`$ itself gives $`d+1\ge1/(8\sqrt H)`$. Hence $`m\le2d`$ for $`s\le c_1/\sqrt H`$ and small enough $`c_1`$, and (3a) gives the claimed exponential error.

There is also a finite version at each reduction $`x`$. For $`M\ge C m`$ assume $`d\ln(mM)+(m-1)H<\ln p`$. An integer test of height at most $`M`$ occurring in (1) then vanishes at $`x`$ exactly when it is divisible by $`P`$, by the nonzero norm bound. Under a start law of bias $`\Delta`$, the relative error for any word with $`1\le s\le c_1/\sqrt H`$ is consequently at most

```math
 C m/M+e^{-c_3/\sqrt H}+\Delta m(C\ln(2M))^{m}                            \tag{3b}
```

for sufficiently small $`H`$ and absolute $`c_3>0`$. To see this for the upper envelope in (1), normalize each majorant by its mean. Its nonzero coefficients are bounded by $`b(j)+O(1/M)`$ at $`|j|\le M`$ and vanish above $`M`$. The sum of squares of this envelope is bounded by an absolute constant. In the two-row-set argument this changes $`a^{-s}`$ to $`C_0^s`$ and $`\kappa`$ to $`\kappa+O(1/M)`$. Each correction product for the lower envelope has one nonnegative difference factor of mean $`2/(M+1)`$. Its coefficients divided by its mean have modulus at most one. Discard this one row before selecting the two disjoint row sets, losing at most one more factor of $`\kappa+O(1/M)`$. The resulting relative error of every normalized product is $`e^{-c_3/\sqrt H}`$ after reducing $`c_1`$. The sum of the constant terms of the correction products is $`O(m/M)A`$, and the modular character errors are exactly those used in (1). This proves (3b) with the indicated norm window.

## A growing first discrepancy on actual prime cycles

For every sufficiently large $`X`$ put $`Q=\ln X`$ and choose $`k`$ to be the largest power of two at most $`cQ/\ln\ln Q`$ with an absolute sufficiently small $`c>0`$. A positive proportion of the primes in $`(X,2X]`$ have a multiplier $`x`$ of order above $`\sqrt p`$ reducing a root of $`T^{2k}-T^k-1`$. On every coset of each such high-order root, outside a common exceptional set of $`O(\sqrt X)`$ dyadic primes, all prescribed words of lengths at most $`3k`$ have their native probabilities times $`1+O(1/k)`$. In particular, with $`d=2k`$,

```math
 R(m)=(1+O(1/k))a^m\ (m\le d),\qquad
 R(d+j)=(1+O(1/k))a^{d+j}(15/8)^j\quad(0\le j\le k).                    \tag{4}
```

The degree really is $`2k`$. For $`\alpha^k=\varphi`$ let $`e=[\mathbb Q(\alpha):\mathbb Q(\sqrt5)]\le k`$. The relative norm $`v`$ of $`\alpha`$ satisfies $`v^k=\varphi^e`$. If the exponent of two in $`e`$ were smaller than that in $`k`$, canceling powers of two would give an even power in the real quadratic field equal to $`\pm\varphi^{\mathrm{odd}}`$. The embeddings of the latter have opposite signs. Thus $`e=k`$. The prime marks exist by taking the complex-conjugation Frobenius class in the fixed normal closure of $`\mathbb Q(\sqrt\varphi,i)`$. It allows a degree-one reduction of the real square root and gives $`p\equiv3\bmod4`$. Every resulting square $`y`$ reducing $`\varphi`$ has a $`k`$th root since $`\gcd(k,p-1)=2`$. The norm sieve and Ford's shifted-prime divisor estimate discard only a vanishing fraction of dyadic primes to ensure $`\mathop{\mathrm{ord}}_p(y)>\sqrt p`$, hence also $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. [Degree-one square and order sieve](when-periodic-signs-detect-dense-zero-subsets-of-geometric-powers.md)

Under native Haar measure the first two phases in each of the $`k`$ residue classes modulo $`k`$ are independent, including across classes. The third is the sum of those two modulo one. The probability all three are inside is $`3a^2/4=3/25`$ by the area in $`[-1/5,1/5]^2`$ where the sum stays in the interval. Every pair in the triple is independent. Thus each prescribed triple has probability at least $`1/25`$ by inclusion-exclusion. This proves the native expression in (4).

For the quantitative prime transfer set $`M=k^2`$. In the products bounding any word through $`3k`$, each Fourier coefficient at a vector $`v`$ is bounded by $`\prod_{i<3k}C/(1+|v_i|)`$, padding absent coordinates by zero with zero-coordinate bound at least one. Write $`G_v=\sum v_i T^i`$ and omit vectors with $`G_v(\alpha)=0`$, which contribute equally in both models. For each remaining vector in $`[-M,M]^{3k}`$, the nonzero integer norm satisfies $`\ln|N(G_v(\alpha))|\le2k\ln(3kM)+3k\ln\varphi`$. It can therefore have $`O(1+k\ln(3kM)/Q)`$ dyadic prime divisors. Sum the displayed coefficient bounds for those vectors whose norms are divisible by $`p`$. The sum of this error over all dyadic primes is at most $`O(1+k\ln(3kM)/Q)(C\ln(2M))^{3k}\le X^{1/8}`$ on decreasing $`c`$. Outside $`O(\sqrt X)`$ primes, the weighted error is at most $`X^{-1/4}`$. Every remaining Fourier term costs at most $`p^{-\delta_{1/2}}`$ times its coefficient bound on each prescribed coset, so decreasing $`c`$ further gives an error $`O(X^{-\delta_{1/2}/2})`$ per product. The one exceptional set works simultaneously for all words, cosets and marked roots.

To compare the native bounding polynomials to the native word probability, take products first within a residue class. The upper product for at most three coordinates differs in mean from the indicator product by $`O(1/M)`$. Indeed each excess has mean $`1/(M+1)`$, and the majorants are uniformly bounded: their overshoot is bounded by $`G^+-G^-`$, a sum of endpoint Fejér kernels divided by $`M+1`$. The mean of a product with one difference in that class is likewise $`O(1/M)`$. Since every nonempty class word has probability at least $`1/25`$, independent multiplication across the classes and the telescoping lower bound give relative error $`O(k/M)`$. The native probability is at least $`25^{-k}`$, so dividing the summed modular error by it still costs $`o(1/k)`$. This proves (4). Equivalently one can use uniform boundedness of the Selberg majorants from their explicit formula. [Interval majorants, minorants and the endpoint Fejér kernel](https://www.iiserkol.ac.in/~kaneenika/Effective-Equidistribution.pdf#page=7)

The per-site count of length-$`g`$ gaps between successive exits equals $`R(g-1)-2R(g)+R(g+1)`$. At $`g=d`$ its ratio to the independent count tends to $`1+(7/8)a^2/(1-a)^2=25/18`$. The same ratio holds if gaps are sampled by elapsed time, since both counts are then multiplied by $`g`$. Thus the first change in the delay distribution is visible at a width of order $`\ln p/\ln\ln\ln p`$ even though every smaller gap has its independent probability to relative error $`O(1/k)`$. The excess in the all-inside probability at width $`d+1`$ is $`(7/8+O(1/k))a^{d+1}`$.

## A slow binary mark in the original window

Put $`n=\lceil\log_2 p\rceil`$ and let $`Y_n`$ be the number of binary subset sums of the first $`n`$ powers. On any sequence with $`Y_n=p^{o(1)}`$ and order at least $`p^\gamma`$, the gap $`G`$ sampled by elapsed time on any specified coset satisfies, uniformly over these cosets,

```math
 \Pr(G=j)\longrightarrow j(1-a)^2a^{j-1}\quad(j\ge1),\qquad
 \frac1n\ln\mathbb E e^{s\min(G,2n)}\longrightarrow 2s\quad(s>0).        \tag{5}
```

All fixed positive moments converge to the corresponding moments of this size-biased geometric law. In particular even complete convergence of fixed moments to the independent values is compatible with the largest possible exponential rate in the second limit, if such slow marks exist.

For each fixed $`m,M`$, every nonzero test $`G`$ in (1) eventually survives. Indeed the observed-atom lift supplies a marked nontorsion unit of log measure tending to zero, with all bounded integral tests in this window lifting to it. The degrees of these units tend to infinity by Northcott finiteness and Kronecker's theorem, so they cannot divide any of the fixed tests. Here its hypothesis follows since the negative log of the largest atom is at most $`\ln Y_n=o(n)`$ and the order is polynomial in $`p`$. First let $`p\to\infty`$ in (1), then $`M\to\infty`$. Each fixed inside/exit word converges to its independent law. The exact gap-count identity gives the first limit, and the uniform superpolynomial tail for elapsed time gives moment convergence. [Observed-atom lift and growing degree](how-much-history-a-predictor-of-prime-cycle-signs-needs.md) · [All-time gap estimates](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#measuring-the-time-between-exits)

Finally the collision probability at width $`2n`$ is at least $`Y_n^{-2}`$, by taking equal endpoints separately in both blocks. The positive Fourier test for the central arc gives $`R(2n)\ge Y_n^{-C}-p^{-\delta_\gamma}`$ on each prescribed coset. A surviving start belongs to a gap of length at least $`2n`$. Its contribution gives the lower exponent in (5), and the truncation at $`2n`$ gives the matching upper bound. [Positive Fourier test with bounded character error](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#a-compactly-supported-fourier-test)
