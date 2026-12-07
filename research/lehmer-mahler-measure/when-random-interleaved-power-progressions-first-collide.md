# When random interleaved power progressions first collide

Select $`s`$ residue classes of exponents modulo $`r`$ and keep all their sites in the first $`n\ge2r`$ powers. How many classes can one sample before two binary words give the same sum? For the degree-ten Salem number of Lehmer, the probability of seeing no collision tends to $`\exp(-6c^5)`$ when $`s\sim c r^{4/5}`$. The same law holds at its prime reductions in the original logarithmic window. The exponent and the constant come from the smallest supports of signed relations.

## The sampling law

Fix $`z\in\mathbb C`$ with $`|z|>1`$. A signed relation is a nonempty sum of distinct nonnegative powers of $`z`$, with coefficients $`\pm1`$, equal to zero. If none exists, every binary mask is dissociated, meaning its subset sums are all distinct. Otherwise let $`w`$ be the minimum number of terms in a relation and $`\mathcal D`$ the collection of its possible weight-$`w`$ supports translated to minimum zero. Put $`\nu=|\mathcal D|`$. Both are finite, as shown below.

Choose $`R`$ uniformly among $`s`$-element subsets of $`\mathbb Z/r\mathbb Z`$. Let $`A`$ contain the indices $`0\le i\lt n`$ whose residues belong to $`R`$. Write $`S_A`$ for its set of binary sums at $`z`$ and $`b_A`$ for the maximum size of a dissociated submask. The probability of including $`j`$ specified distinct residues is $`\tau_j=(s)_j/(r)_j`$, where $`(s)_j`$ is a falling factorial, zero if $`j>s`$. One can instead sample the residues independently with probability $`\theta`$ and set $`\tau_j=\theta^j`$.

As $`r\to\infty`$, uniformly over $`n\ge2r`$, the number of distinct circular occurrences of members of $`\mathcal D`$ in $`R`$ converges in law to a Poisson variable of mean $`\nu c^w`$ if $`s\sim c r^{1-1/w}`$, for each fixed $`c>0`$. In particular,

```math
\Pr(A\text{ is dissociated})\longrightarrow
\begin{cases}
1 & s/r^{1-1/w}\to0,
\\ \exp(-\nu c^w) & s/r^{1-1/w}\to c\in(0,\infty),
\\ 0 & s/r^{1-1/w}\to\infty .
\end{cases}                                                     \tag{1}
```

In the independent model replace $`s/r^{1-1/w}`$ by $`\theta r^{1/w}`$. The number of distinct sums and the dissociation rank also have first-order formulas. For all sufficiently large $`r`$, with constants depending only on $`z`$,

```math
\begin{aligned}
\mathbb E\big[|A|\ln2-\ln |S_A|\big]
 &=\nu n\tau_w\ln\frac{2^w}{2^w-1}
       +O_z(n\tau_{w+1}+\tau_w),
\\ \mathbb E\big[|A|-b_A\big]
 &=\nu n\tau_w+O_z(n\tau_{w+1}+\tau_w).
\end{aligned}                                                    \tag{2}
```

The errors are little-oh of $`n\tau_w`$ when $`s\ge w`$, $`s/r\to0`$, or when $`0\lt\theta\to0`$ in the independent model. The leading terms count all occurrences on the original interval, including repetitions in successive periods.

## Separation and counting

For each fixed $`j`$, nonzero signed sums of at most $`j`$ distinct nonnegative powers have modulus bounded below by a constant $`c_j(z)>0`$. Prove this by induction. In a counterexample sequence tending to zero the highest exponents $`N`$ must be unbounded. Take a subsequence on which the number of terms and each sign are fixed and each offset below $`N`$ is fixed or tends to infinity. After division by $`z^N`$, the terms with fixed offsets sum to zero. They cancel exactly at every member of the subsequence. Removing them leaves the same nonzero value with fewer terms, contradicting induction.

Choose $`g`$ with $`|z|^{-g}/(1-|z|^{-1})\lt c_w(z)`$. Sort the chosen integer sites and cut them at successive gaps larger than $`g`$. Whenever every resulting cluster has at most $`w`$ sites, equality of two binary sums is equivalent to equality of their sums in every cluster. Indeed, divide the contribution of the highest cluster having different values by the power at its first site. Its modulus is at least $`c_w(z)`$, and even the sum of the absolute values at all lower sites is smaller. Consequently the cardinalities multiply and the ranks add. A minimum relation has every gap at most $`g`$, so all shapes in $`\mathcal D`$ lie in $`[0,W]`$ with $`W=(w-1)g`$. On such a support there is only one signing up to overall sign, since two distinct nonopposite signings would yield a shorter relation by subtraction and division by two. Its cluster therefore has exactly one colliding pair of binary words, $`2^w-1`$ distinct sums and rank $`w-1`$.

Take $`r>2wg+2`$. The $`\nu r`$ circular patterns given by all translates of these shapes are distinct. Each has a unique longest circular gap, the one preceding its normalized first site. Each occurrence in $`R`$ has a copy inside $`[0,n)`$, even across the period boundary, by using the representative of its first site in $`[0,r)`$ and $`n\ge2r`$. If the original mask contains a collision without any such pattern, some cluster contains at least $`w+1`$ sites. This requires $`w+1`$ distinct sampled residues within a circular arc of length $`wg`$, an event of probability $`O_z(r\tau_{w+1})`$.

At the critical scale, the number of ordered disjoint $`k`$-tuples of circular patterns is $`(\nu r)^k+O_{z,k}(r^{k-1})`$, since each pattern intersects only a bounded number of others. Their joint inclusion probability is $`\tau_{kw}\sim(c r^{-1/w})^{kw}`$. Among ordered tuples of distinct patterns with an overlap, those with $`\ell`$ connected components of the intersection graph have $`O_{z,k}(r^\ell)`$ choices and at least $`w\ell+1`$ sites in their union. Their total contribution to the $`k`$th factorial moment tends to zero. This gives the stated Poisson law. The extra probability $`O_z(r\tau_{w+1})`$ tends to zero at the critical scale. In the subcritical regime the expected pattern count and this extra probability both tend to zero. In the supercritical regime couple the sample with one at any fixed critical parameter and then let that parameter increase. This proves (1) in both models.

For (2), the expected number of activated pattern copies in the original interval is $`\sum_{D\in\mathcal D}(n-\max D)\tau_w=\nu n\tau_w+O_z(\tau_w)`$. Call a site bad if it lies in a cluster with more than $`w`$ sites. Each bad site lies in a group of $`w+1`$ sampled sites within distance $`wg`$ of it, so the expected number of bad sites is $`O_z(n\tau_{w+1})`$. Removing all of them leaves separated clusters of size at most $`w`$ and destroys at most $`w\nu`$ pattern copies per deleted site. A surviving cluster loses one bit of rank and $`\ln(2^w/(2^w-1))`$ of log cardinality exactly when it is a minimum pattern. Restoring one site increases the rank deficit by at most one and the log-cardinality deficit by at most $`\ln2`$. Both deficits are nondecreasing under restoration, which finishes the estimate.

## Six minimum supports for Lehmer’s number

Let $`\lambda=1.1762808\ldots`$ be the Salem root of $`P(T)=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$. Here $`w=5`$ and $`\nu=6`$. With sign $`+`$ at the constant term, every row below has successive coefficients $`(+,-,-,-,+)`$.

| First site | Second | Third | Fourth | Last |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 13 | 16 | 19 |
| 0 | 2 | 10 | 11 | 15 |
| 0 | 3 | 6 | 18 | 19 |
| 0 | 3 | 7 | 11 | 14 |
| 0 | 4 | 5 | 13 | 15 |
| 0 | 5 | 6 | 7 | 12 |

The degree-12 and degree-14 rows are the two reciprocal short Salem polynomials for $`\lambda`$ recorded by McKee and Smyth. The sampling count includes the four nonreciprocal rows, in two reversal pairs. [McKee and Smyth, *Short Salem polynomials*, Theorem 1 and Table 1](https://arxiv.org/html/2605.19013v1)

Here is a bound making the enumeration exhaustive. In a minimum relation of weight $`u`$, consider a gap $`a_{k+1}-a_k`$ after the first $`k`$ sites. Normalize the suffix by dividing by $`\lambda^{a_{k+1}}`$. The resulting nonzero algebraic integer has modulus at most $`k\lambda^{a_k-a_{k+1}}`$ at $`\lambda`$ by the relation, at most $`u-k`$ at $`1/\lambda`$ by its nonnegative exponents, and at most $`\min(k,u-k)`$ at each of the eight unit-circle embeddings using either part. Its absolute norm is at least one. Thus

```math
\lambda^{a_{k+1}-a_k}\le k(u-k)\min(k,u-k)^8.
```

The unique real root above one satisfies $`\lambda>7/6`$ by $`P(7/6)\lt0`$. Summing the corresponding integer gap bounds gives maximum spans $`0,8,58,110`$ for weights $`2,3,4,5`$. The verifier pins the constant sign and joins the lower and upper halves of each candidate by a modular evaluation at a root of $`P`$. Every match is then tested by its exact integer remainder modulo $`P`$. There are zero returns at weights two through four and precisely the six rows at weight five. In (2) the two leading coefficients are therefore $`6\ln(32/31)`$ and $`6`$. [Run the exact enumeration](verify_lehmer_minimum_signed_returns.py)

## Original-width reductions and the limit of the test

For a fixed algebraic unit $`\alpha`$ with expanding conjugate $`z`$, put $`H=\ln M(\alpha)`$ and $`d=[\mathbb Q(\alpha):\mathbb Q]`$. At every prime root $`x`$ of its minimal polynomial and every width with $`n^d e^{(n-1)H}\lt p`$, all binary partitions of all masks agree at $`x`$ and $`z`$. Indeed a nonzero signed difference $`G(\alpha)`$ has absolute norm at most $`n^d e^{(n-1)H}`$, and a zero at $`x`$ would make that integer divisible by $`p`$. This applies for every sufficiently large reduction whenever $`n/\ln p\to C>0`$ with $`CH\lt1`$. In particular (1) and (2) apply without increasing the original width, for any $`r\to\infty`$ with $`2r\le n`$. For each fixed source a positive proportion of primes in every large dyad have a root of order exceeding $`p^{1/2+\eta_\alpha}`$ for some $`\eta_\alpha>0`$. [Order estimate at a fixed source](weighted-binary-collisions-on-power-strides-in-a-prime-cycle.md#why-a-logarithmic-lower-cutoff-is-needed)

At $`\lambda`$ the full ordinary binary support has log cardinality $`n\ln\lambda+O_\lambda(\ln(2n))`$. Its real subset sums have gaps at most one by induction, since $`\lambda^j\le1+\sum_{i\lt j}\lambda^i`$, and extend from zero to $`(\lambda^n-1)/(\lambda-1)`$. For the upper bound, the conjugate vectors belong to the fixed lattice of $`\mathbb Z[\lambda]`$ in a box with side lengths $`O_\lambda(\lambda^n)`$ at the expanding embedding, $`O_\lambda(1)`$ at the contracting embedding and $`O(n)`$ at each other real coordinate. Thickening the box by a bounded fundamental domain gives the upper estimate. On the same prime reductions the complete word therefore has exponential rate $`\ln\lambda`$, while a random set of $`o(r^{4/5})`$ entire residue classes is fully dissociated with probability tending to one. Even deterministically, any four progressions of respective strides greater than $`4g`$ meet an interval of length $`4g`$ in at most four distinct sites, so the separation argument gives full dissociation on their union. These samples can certify independent sites. Multiplying their individual cardinalities to estimate the whole word also requires controlling relations between the sampled classes.
