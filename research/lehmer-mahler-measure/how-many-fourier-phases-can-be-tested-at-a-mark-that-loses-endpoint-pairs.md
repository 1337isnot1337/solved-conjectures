# Growing sets of Fourier phases at the same mark that loses endpoint pairs

Put $`n=\lfloor\log_2p\rfloor`$. For a nonempty set $`J\subseteq\{0,\ldots,n-1\}`$ and a mark $`y\in\mathbb F_p^\times`$, let $`\Delta_p(J,y)`$ be the supremum, over circle arcs $`I_i`$, of

```math
 \left|\Pr_\xi\{(\xi y^i\bmod p)/p\in I_i\text{ for all } i\in J\}
                  -\prod_{i\in J}\Pr_\xi\{(\xi y^i\bmod p)/p\in I_i\}\right|,
```

where $`\xi`$ is one uniform element of $`\mathbb F_p`$. Let $`K`$ count the distinct ordinary subset sums of the first $`n`$ powers and let $`\beta=1.176280818\ldots`$ be Lehmer's degree-ten Salem number. Fix $`\eta>0`$. On a set of primes of positive relative lower density there are marks $`y`$ of order greater than $`p^{1/3}`$ with

```math
 \ln\beta\le\frac{\ln K}{n}\le\ln\beta+\eta,\qquad
 |S_{2n}(y)|\le K^2e^{-\kappa n},                                         \tag{1}
```

where $`\kappa>0`$ depends only on $`\eta`$. Thus two independent ordinary fair binary words collide with probability at least $`1/K\ge p^{-(\ln\beta+\eta)/\ln2}`$. The same marks have the following bounds for growing sets of original Fourier phases.

At each mark there is a native unit $`\alpha`$ reducing to $`y`$. For every $`J`$ of size $`r`$ for which $`\{\alpha^i:i\in J\}`$ is linearly independent over $`\mathbb Q`$,

```math
 \Delta_p(J,y)\le\min\!\left\{1,\frac{C n^{10}}{p}
                              \left(\frac{C n}{r}\right)^{3r}\right\} .     \tag{2}
```

The constant $`C`$ is absolute, and the prime threshold may depend on $`\eta`$. One prime set works for every size and every eligible choice. In particular all independent selections with $`r=o(n)`$ have error at most $`p^{-1+o(1)}`$, including selections chosen after seeing the prime and mark. For a uniform random $`r`$-element selection at that same prime, there is a fixed integer $`4\le g\le5`$ such that

- if $`r=o(n^{1-1/g})`$, the error is at most $`p^{-1+o(1)}`$ with probability tending to one;
- if $`r/n^{1-1/g}\to\infty`$, the error is bounded below by a fixed positive constant with probability tending to one.

Here $`g`$ depends only on a finite list of powers specified below. The probability in these two statements is over the selection, with $`p,y`$ already fixed.

## The native unit and the simultaneous prime exclusions

Use the radical construction for (1). Choose a fixed $`M\ge12`$ sufficiently large for the one-block support bound there. In each dyad $`X=2^n\le p<2X`$ choose two distinct primes $`s`$ with $`M+1/3<n/s<M+2/3`$. Existence follows from the prime number theorem for this fixed interval of ratios. Each $`\alpha_s=\beta^{1/s}>0`$ has degree $`10s`$ and Mahler measure $`\beta`$ for all sufficiently large $`n`$. The cited construction removes a set of relative prime density zero and selects one candidate with $`\gcd(s,p-1)=1`$ at the remaining primes splitting completely in the fixed normal closure of $`\mathbb Q(\beta)`$. The chosen $`\alpha=\alpha_s`$ reduces to the mark $`y`$. At each of these primes the one-block support survives faithfully. Each residue class modulo $`s`$ loses at least one endpoint pair across adjacent blocks, proving (1). Tightening the interval for $`n/s`$ as above preserves that argument. [Radical construction and its positive-density prime set, equation (5)](how-many-ordinary-endpoints-survive-in-widely-spaced-copies-of-one-power-list.md#a-linear-guard-can-still-lose-exponentially-many-endpoint-tuples).

For $`1\le k\le n`$ define a decreasing coefficient-product cutoff

```math
                  D_k=Xn^{-10}(A n/k)^{-2k}
```

with a sufficiently large absolute $`A\ge e`$. For each of the two candidates, list all integer polynomials $`Q`$ with exactly $`k`$ nonzero coefficients, exponents in $`[0,n)`$, and product of absolute coefficients at most $`D_k`$. Omit $`k`$ when $`D_k<1`$. The number of ordered $`k`$-tuples of positive integers of product at most $`D`$ is bounded by $`D^\sigma\zeta(\sigma)^k`$ for every $`\sigma>1`$. With $`\sigma=1+k/\ln D`$ and $`\zeta(\sigma)\le1+1/(\sigma-1)`$ it is at most $`D[e(1+\ln D/k)]^k`$ for $`D>1`$; the same bound holds at $`D=1`$ directly. The $`2^k\binom nk`$ choices of signs and sites therefore give at most $`D_k(A n/k)^{2k}=Xn^{-10}`$ labels for each $`k`$, since $`\ln D_k\le n\ln2`$.

Whenever $`Q(\alpha_s)\ne0`$, its absolute integral norm has logarithm at most $`10s\ln(kD_k)+(n-1)\ln\beta=O_M(n^2)`$. Indeed each conjugate $`z`$ contributes at most $`kD_k\max(1,|z|)^{n-1}`$. Thus each label with nonzero native value excludes only $`O_M(n)`$ dyadic prime divisors of that norm. All labels, sizes and both candidates together exclude $`O_M(X/n^8)`$ primes, a set of relative natural density zero. At every retained prime and every independent $`r`$-site selection, a nonzero modular relation among those sites must have coefficient product greater than $`D_r`$. Its actual support has size $`k\le r`$, and $`D_k\ge D_r`$. A rationally independent selection has nonzero native reading for every such relation.

## A rectangular discrepancy estimate from coefficient products

More generally suppose a list of $`r`$ residues has no nonzero integer frequency relation with product of its nonzero coefficient magnitudes at most $`D`$, where $`2\le D<p`$. Write $`L=\lfloor\log_2D\rfloor`$. Let $`\mu`$ be the law of the phases for one common multiplier $`\xi`$, and $`\nu`$ their product-grid law. A product of coordinate trigonometric polynomials with respective degrees at most $`2^{l_i}`$ has **the same integral** under the two laws if the nonnegative levels satisfy $`\sum l_i\le L`$. On expansion, every nonconstant Fourier character of that product has coefficient product at most $`2^L\le D`$, so both integrals vanish on the character. The common integral is the product of the one-dimensional Haar integrals because every degree is below $`p`$. This also applies to products on fewer than $`r`$ coordinates.

For an arc indicator $`f_i`$ and each $`l\ge0`$, take the midpoint $`S_{i,l}`$ of its degree-$`2^l`$ Selberg majorant and minorant and their nonnegative half-difference $`E_{i,l}`$. Then $`|f_i-S_{i,l}|\le E_{i,l}`$ and $`\int E_{i,l}\le2^{-l}`$. Arc endpoints may be placed off the grid without changing either probability. Put $`\delta_{i,0}=S_{i,0}`$ and $`\delta_{i,l}=S_{i,l}-S_{i,l-1}`$ for $`l\ge1`$. Their absolute values have nonnegative polynomial majorants of degree at most $`2^l`$ and Haar integral at most $`3\cdot2^{-l}`$. At level zero use $`1+E_{i,0}`$, and at positive levels use $`E_{i,l}+E_{i,l-1}`$. [Murty and Prabhu, periodic Selberg polynomials and their integrals, section 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/03E27C13381CFAF3DF87B2A69A84B07D/S0004972718001648a.pdf#page=4).

Start with level budget $`L`$. At coordinate $`i`$ with remaining budget $`m`$, write $`f_i=\sum_{l=0}^m\delta_{i,l}+(f_i-S_{i,m})`$. Continue in the terms involving $`\delta_{i,l}`$ with budget $`m-l`$. All terms reaching the last coordinate through the polynomial sums have identical integrals. The error term first taken at coordinate $`k`$, after levels $`l_1,\ldots,l_{k-1}`$ totaling at most $`L`$, is bounded in magnitude by

```math
       \left(\prod_{i\lt k}|\delta_{i,l_i}|\right) E_{k,L-\sum_{i\lt k}l_i}.
```

The unexpanded indicators have magnitude at most one. Replacing the absolute values by their polynomial majorants uses exactly the available total degree levels. Under either law the integral of this envelope is at most $`3^{k-1}2^{-L}`$. There are $`\binom{L+k-1}{k-1}`$ choices of the preceding levels, counted by adding the remaining budget as a final coordinate. Consequently the discrepancy for every rectangle is at most

```math
 2\sum_{k=1}^r 3^{k-1}2^{-L}\binom{L+k-1}{k-1}
 \ \le\ \frac{C^r}{D}\binom{L+r}{r}.
```

Using $`D=D_r`$, $`L\le n`$ and $`\binom{L+r}{r}\le(e(L+r)/r)^r`$ proves (2) after changing the absolute constant. If $`D_r<2`$, the right side before taking the minimum in (2) exceeds one. An estimate against continuous Haar arc lengths adds at most $`2r/p`$ by coordinatewise comparison.

## When a uniform random selection first detects a native equation

Define $`g`$ to be the minimum number of nonzero coefficients in a nonzero rational polynomial of degree at most $`M`$ vanishing at $`\beta`$. A Salem number of degree greater than two satisfies no binomial or trinomial with nonzero rational coefficients. Thus $`g\ge4`$. Multiplying Lehmer's minimal polynomial by $`T^2-T+1`$ gives the five-term multiple $`1-T^5-T^6-T^7+T^{12}`$, so $`g\le5`$. [Trinomial lemma and its Salem specialization](three-fourier-phases-at-high-order-multipliers-with-small-binary-support.md#the-cost-in-mahler-measure-of-any-trinomial).

Each of the $`s`$ exponent classes has $`M`$ or $`M+1`$ sites, and at least $`s/3`$ have $`M+1`$ sites. The elements $`1,\alpha_s,\ldots,\alpha_s^{s-1}`$ are independent over $`\mathbb Q(\beta)`$. A rational relation on the selected sites must therefore restrict to a rational relation on the powers of $`\beta`$ in at least one class. In particular, any selection with fewer than $`g`$ sites per class is independent. For a uniform $`r`$-subset the probability that some class contains at least $`g`$ sites is at most $`s\binom{M+1}{g}(r/n)^g`$. This proves the first random-selection conclusion by (2).

Fix the $`g`$ sites of one minimizing relation, with integer nonzero coefficients $`a_1,\ldots,a_g`$ after clearing denominators. In each class of length $`M+1`$ these same sites in normalized exponents form a witness. The number of witnesses entirely selected has mean at least $`(s/3)(r)_g/(n)_g`$, using falling factorials. Different class witnesses are disjoint; their indicators have nonpositive covariance in sampling without replacement. Indeed, conditional on containing one, the probability of containing a second changes from $`(r)_g/(n)_g`$ to $`(r-g)_g/(n-g)_g`$ when $`r\ge2g`$, and to zero otherwise. Thus the variance of the witness count is at most its mean. The mean tends to infinity when $`r/n^{1-1/g}\to\infty`$, so a witness occurs with probability tending to one.

Its $`g`$ phases satisfy $`\sum_j a_j X_j=0\bmod1`$ identically. Take arcs around a point for which this sum equals $`1/2\bmod1`$, with all radii less than $`1/(8\sum_j|a_j|)`$ and fixed positive. Their product misses every realized phase tuple and has product-grid mass bounded below uniformly for large $`p`$. Give every remaining site the whole circle. This proves the second conclusion at the same mark as (1). The transition concerns marginal rectangle tests, while the uniform lower bound sought in Lehmer's conjecture concerns the original whole-word support.

## Critical scaling for rectangle tests

Fix $`1/3<\theta<2/3`$. Both candidate primes above may be chosen with $`n/s\to M+\theta`$: the prime number theorem gives two primes within every fixed relative neighborhood of $`n/(M+\theta)`$ for all sufficiently large $`n`$, so the two nearest candidates have relative error tending to zero. For $`m=M,M+1`$, write $`C_m^{\rm rat}`$ for the number of distinct $`g`$-element sets $`J\subseteq[0,m)`$ on which the powers of $`\beta`$ are linearly dependent over $`\mathbb Q`$. Count each support once. Suppose $`r/n^{1-1/g}\to\lambda`$ with $`0<\lambda<\infty`$. Then the probability that the discrepancy satisfies (2) tends to $`e^{-\Lambda}`$, where

```math
    \Lambda=\lambda^g
             \frac{(1-\theta)C_M^{\rm rat}+\theta C_{M+1}^{\rm rat}}
                  {M+\theta}.
```

The number $`Z`$ of such supports contained in the selection converges in distribution to a Poisson variable of mean $`\Lambda`$. Indeed, there are $`n-Ms`$ long lanes and $`(M+1)s-n`$ short lanes. Let $`B`$ be the total number of $`g`$-site witnesses across them, so $`B/n\to\Lambda/\lambda^g`$. For a fixed positive integer $`k`$, there are $`B^k+O_{M,k}(n^{k-1})`$ ordered $`k`$-tuples of distinct witnesses in different lanes. Their common selection probability is $`(r)_{kg}/(n)_{kg}`$. Tuples of distinct witnesses occupying only $`j<k`$ lanes have at least $`jg+1`$ sites in their union and there are $`O_{M,k}(n^j)`$ such tuples. Their total contribution to the $`k`$th factorial moment is $`O_{M,k,\lambda}(n^{-1/g})`$. Hence all factorial moments tend to $`\Lambda^k`$, giving the Poisson law.

The probability of any lane with more than $`g`$ selected sites is $`O_M(n(r/n)^{g+1})=o(1)`$. On its complement, $`Z=0`$ gives an independent selection and (2) applies. Each witness counted by $`Z`$ supplies a rectangle of discrepancy at least $`c_M>0`$, by taking the minimum in the preceding arc argument over the finite list of rational supports. Thus the probability of discrepancy at least $`c_M`$ tends to $`1-e^{-\Lambda}`$. The intensity here counts rational dependencies. In the ordinary binary endpoint experiment, a witness must admit coefficients $`\pm1`$.

## A mark with threshold exponent four fifths

Taking $`M=2048`$ gives $`g=5`$. The finite certificate computes the residues of $`1,T,\ldots,T^{2048}`$ in $`\mathbb F_{65521}[T]/(P)`$, using Lehmer's monic polynomial $`P`$. A possible dependence among four distinct powers can be shifted to start at exponent zero since $`T`$ is invertible. For each second exponent $`a`$ the certificate takes the quotient by the span of $`1,T^a`$ and verifies that the residues of $`T^b`$, $`a<b\le2048`$, are nonzero and pairwise nonproportional. This certifies rational independence of every four columns by nonzero integer minors. The five-term multiple above then gives the exact value of $`g`$. [Exact four-site certificate](verify_lehmer_four_site_independence.py).

At this choice of $`M`$, the exponent $`\log_p K`$ is less than $`0.280`$. For $`m=2048,2049`$ each nonzero difference between two native $`m`$-site readings at $`\beta`$ has magnitude at least $`(1-1/\beta)m^{-8}`$. Its integral norm is nonzero, its value at the reciprocal conjugate is at most $`(1-1/\beta)^{-1}`$, and the other eight conjugate values are each at most $`m`$. The readings lie in an interval of length at most $`\beta^m/(\beta-1)`$, so their number is at most $`(1+\beta/(\beta-1)^2)m^8\beta^m`$. Evaluating $`P`$ at $`11762/10000`$ and $`11763/10000`$ brackets the unique root above one. This gives $`1+\beta/(\beta-1)^2<39`$. For both values of $`m`$ the exact integer inequality

```math
        (39m^8)^{25}\,11763^{25m}<2^{7m}\,10000^{25m}
```

bounds the number of lane readings by $`2^{0.280m}`$. Multiplication across the independent lanes gives the claimed bound on $`K`$. In particular this positive-density example has collision probability at least $`p^{-0.280}`$, exponential loss under width doubling, and near-$`p^{-1}`$ discrepancy for a typical random selection of $`o(n^{4/5})`$ sites. Random selections of $`r\gg n^{4/5}`$ sites have discrepancy bounded below with probability tending to one whenever $`r/n^{4/5}\to\infty`$. [Counts of ordinary endpoints on random selections](when-randomly-selected-powers-first-lose-distinct-binary-sums.md).
