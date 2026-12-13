# How the shortest relation controls binary collisions and closed-walk meetings

Write $`S_n(y)`$ for the set of sums obtained by choosing or omitting each of $`1,y,\ldots,y^{n-1}`$ in the cyclic group $`C_p`$ of prime order. The finite-group question asks whether there is a fixed $`\delta>0`$ such that, for every prime in a density-one set, **every** multiplier of order greater than $`p^{1/3}`$ gives $`|S_n(y)|\ge p^\delta`$ at $`n=\lfloor\log_2p\rfloor`$. This is equivalent to Lehmer's conjecture. The forward implication follows from Theorem 4(c) of Breuillard and Varjú, allowing a factor of two to pass from degree $`n`$ to width $`n`$. For the converse, if Lehmer fails, their Lemma 5 bounds the number of binary sums for a fixed nontorsion unit $`\alpha`$ at width $`n`$ by $`O_\alpha(n^{C_\alpha}M(\alpha)^n)`$. Choose $`\ln M(\alpha)<\delta\ln2/2`$. Primes splitting completely in its normal closure have positive density. Discard those in $`[X,2X)`$ dividing the product of the nonzero absolute norms of $`\alpha^j-1`$ for $`1\le j\le(2X)^{1/3}`$. The logarithm of this product is $`O_\alpha(X^{2/3})`$, so these exclusions have density zero. A reduction at each remaining split prime has the required order and fewer than $`p^\delta`$ sums for large $`p`$. [Finite-field criterion and Lemma 5](https://arxiv.org/pdf/1810.13363#page=3)

Take $`n=\lfloor\log_2p\rfloor`$ and $`y\in\mathbb F_p^\times`$ of order $`q>p^{1/3}`$. Write $`c_m`$ for the probability that two independent fair binary sums on the first $`m`$ powers of $`y`$ agree, with $`c_0=1`$ and $`H_2(m)=-\ln c_m`$. Let $`g`$ be the least width of a nonzero signed relation, a polynomial with coefficients in $`\{-1,0,1\}`$ of degree $`g-1`$ vanishing at $`y`$. At every sufficiently large prime, uniformly over all these multipliers,
```math
 H_2(n)\gg \max\left\{g-1,\ n\left(\frac{\ln\ln(3g)}{\ln(3g)}\right)^3\right\}.  \tag{1}
```
In particular the same lower bound holds for the logarithm of the number of distinct subset sums. If a multiplier sequence has $`H_2(n)=o(n)`$ it necessarily has $`g\to\infty`$ and $`g=o(n)`$. The estimate allows such intermediate widths, so the uniform positive exponent in Lehmer's conjecture remains open.

## Lifting just the shortest relation

Let $`b_n`$ be the largest number of positions with distinct binary subset sums. Conditioning on all other positions gives $`H_2(n)\ge b_n\ln2`$. Pigeonholing gives $`g\le n+1`$, and the first $`g-1`$ powers are dissociated. Write $`w(g)=(\ln\ln(3g)/\ln(3g))^3`$. If $`g\ln(2n)>(\ln p)/4`$, then $`g\gg n/\ln n`$ and $`\ln g\asymp\ln n`$. In that case $`g-1\gg n w(g)`$ already.

Otherwise choose a shortest relation $`f`$. Its end coefficients are $`\pm1`$. Normalize its leading coefficient and take a monic irreducible factor $`P`$ with $`P(y)=0`$ modulo $`p`$. Its roots are units, and $`d=\deg P<g`$. If $`P`$ were cyclotomic of order $`a`$, then $`q\mid a`$ and $`d=\varphi(a)\ge\varphi(q)\ge\sqrt{q/2}>n`$ at every sufficiently large prime. The elementary totient inequality follows by factoring over the prime powers. Thus any complex root $`\alpha`$ of $`P`$ is nontorsion. Put $`H=\ln M(P)`$. Multiplicativity of Mahler measure and Jensen's inequality on the unit circle give $`H\le\ln M(f)\le\ln\|f\|_2\le(\ln g)/2`$.

Take $`t=\lfloor(\ln p)/(4\max(1,H))\rfloor\le n`$. For each signed word $`A`$ of width $`t`$ for which $`A(\alpha)\ne0`$, its nonzero absolute norm is at most $`t^d e^{(t-1)H}<p`$. This follows by bounding each conjugate sum separately and using $`d\ln t\le g\ln(2n)\le(\ln p)/4`$. An equality at the finite multiplier would make that integer divisible by $`p`$, since $`\alpha\mapsto y`$ gives a map from $`\mathbb Z[\alpha]`$ to the field. Thus every dissociated set of positions at $`\alpha`$ within the prefix of width $`t`$ is also dissociated at $`y`$.

Here is the needed uniform estimate for dissociated positions at a nontorsion unit $`\alpha`$. Let $`k`$ be the first power of two with $`\ln M(\beta)\ge\ln 2`$, where $`\beta=\alpha^k`$. If $`e=[\mathbb Q(\alpha):\mathbb Q(\beta)]`$, counting embeddings gives $`\ln M(\beta)=(k/e)H`$. Under doubling, $`k/e`$ stays constant or doubles, and tends to infinity because $`e\le d`$. Consequently $`e/k\gg\min(1,H)`$. The entropy theorem for Bernoulli convolutions gives a fixed positive entropy rate at $`\beta`$. The fair signed-bit and zero-one laws differ by an invertible affine map. Subadditivity of the finite entropies gives at least $`\exp(c_0 m)`$ distinct binary sums in every width $`m`$, with absolute $`c_0>0`$. [Breuillard and Varjú, Theorem 5](https://arxiv.org/pdf/1510.04043#page=3)

Take the lexicographically first binary word for each sum at $`\beta`$. If these representatives realize every pattern on a set of positions, its subset sums must be distinct. Two different patterns giving the same sum would allow the later pattern to be replaced by the earlier one in a first representative. By the Sauer–Shelah lemma, $`\exp(c_0m)`$ representatives therefore give at least $`c_1m`$ dissociated positions for an absolute $`c_1>0`$. Indeed a family shattering at most $`s`$ positions has size at most $`\sum_{j=0}^s\binom mj`$. Repeat these positions in each of the $`e`$ classes $`ki+r`$, $`0\le r<e`$. The powers $`1,\alpha,\ldots,\alpha^{e-1}`$ are independent over $`\mathbb Q(\beta)`$, so the union is dissociated at $`\alpha`$. If $`b_u(\alpha)`$ denotes the maximum number of dissociated positions in width $`u`$, this proves $`b_{mk}(\alpha)\ge c_1em`$. Restricting a dissociated set to consecutive intervals gives $`b_{u+v}(\alpha)\le b_u(\alpha)+b_v(\alpha)`$. Thus $`b_t(\alpha)/t`$ is at least the limiting density, which is at least $`c_1 e/k\gg\min(1,H)`$. [Sauer's subset bound](https://doi.org/10.1016/0097-3165(72)90019-2)

Dobrowolski's theorem in degrees $`d<g`$ gives $`H\gg w(g)`$, with bounded degrees absorbed into the constant. It follows that $`b_n/n\gg\min(1,H)/\max(1,H)`$. When $`H\le1`$ the right hand side is $`H`$. When $`H>1`$ it is at least $`2/\ln g\gg w(g)`$. This proves (1) using just one polynomial and a single transferred prefix. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

## Counting every possible set of meetings

For any width $`N`$ with $`y^N\ne1`$, two independent uniform binary tapes have unique closed walks on $`v\mapsto yv+b`$. Let $`V_N`$ count how many of the $`N`$ cyclic stages place them at the same vertex. Write $`G=\min(g,N)`$. With an absolute constant, for every $`1\le k\le N`$ one has
```math
 2^{-k}c_{N-k}\le \Pr(V_N\ge k)
 \le \exp\!\left(C\frac{N\ln(eG)}G\right)2^{-k}c_{N-k}.  \tag{2}
```
The lower bound asks for the first $`k`$ digit pairs to agree and for the remaining block to have zero difference displacement. The full closed difference trajectory then starts at zero and stays there for these prescribed steps.

If the exact nonempty contact set $`S`$ is proper, let $`v=|S|`$ and let $`j`$ be its number of cyclic runs. For contact at all its sites, $`v-j`$ one-step displacements have to vanish. The other complementary arcs, from the last contact of one run through the first of the next, have lengths $`m_i\ge2`$ with $`\sum_i m_i=N-v+j`$. Their displacements must separately vanish. These conditions suffice by uniqueness of the closed difference trajectory. Their joint probability is $`2^{-(v-j)}\prod_i c_{m_i}`$. If the contact set is *exactly* $`S`$, each of the complementary arcs must actually leave zero, so its digits give a nonzero signed return and $`m_i\ge g`$. Hence $`j\le N/G`$.

Independence of consecutive blocks gives $`c_{a+b}\ge c_a c_b`$. Convolution also gives $`c_{a+1}\le c_a`$, and $`c_{a+1}\ge c_a/2`$ by agreeing on the new bit. Consequently $`2^{-v}c_{N-v}`$ decreases in $`v`$. The contribution of each candidate pattern of size $`v\ge k`$ is at most $`2^j 2^{-k}c_{N-k}`$. A proper cyclic set with $`j`$ runs is specified by its $`2j`$ boundary edges and one initial membership bit. Summing $`2^{j+1}\binom N{2j}`$ up to $`j\le N/G`$ costs at most $`\exp(CN\ln(eG)/G)`$ by the binomial bound, using the trivial exponential bound for $`G\le4`$. The all-contact pattern has probability $`2^{-N}`$. This proves (2).

There is an exact coefficient version. Let $`f_l`$ be the first positive return probability at length $`l`$ of the difference walk $`u\mapsto yu+b-b'`$ started at zero. For $`1\le v\le N`$,
```math
 \Pr(V_N=v)=\frac N v[z^N]\left(\sum_{l\ge1} f_l z^l\right)^v .
```
Mark a contact, use independent strict excursions at its successive cyclic spacings, then divide by the number $`v`$ of possible marked contacts. In the sum for a marked contact its stage has $`N`$ choices, and the closed difference root is uniquely fixed. In particular $`f_1=1/2`$ and $`f_l=0`$ for $`1<l<g`$.

## Recovering the original collision from a half-length occupation

Take $`N=2n`$ and $`k=n`$. At every sequence of eligible marks with $`g\to\infty`$, (1) makes $`n\ln(eg)/g=o(H_2(n))`$. Equation (2) therefore gives
```math
 -\ln\!\big(2^n\Pr(V_{2n}\ge n)\big)=(1+o(1))H_2(n).  \tag{3}
```
After summing over all ways the two walks can meet for at least half their stages, the corrected logarithmic cost agrees to first order with the cost of closing the complementary block in the lower-bound construction. More generally (2) has an error $`o(H_2(n))`$ in the logarithm for $`N\asymp n`$ and $`G\to\infty`$. If $`N=n`$ and $`H_2(n)=o(n)`$, uniformly for $`1\le k\le n`$ one gets $`-\ln\Pr(V_n\ge k)=k\ln2+o(n)`$. In that case every positive contact fraction has an explicit exponential rate, although the single-stage collision still has subexponential cost.

There is a quantitative relative error in (3). For $`g\to\infty`$,
```math
 0\le \ln\!\frac{\Pr(V_{2n}\ge n)}{2^{-n}c_n}
      \ll 1+H_2(n)\frac{\ln(eg)}{g}.  \tag{4}
```
In an exact pattern each nonsingleton spacing $`m_i`$ has $`f_{m_i}\le c_{m_i}\le 2^{1-g}`$, by conditioning on the first $`g-1`$ bits of one of the two words. For $`0<\epsilon<1`$, interpolation with the preceding product bound gives
```math
 \prod_i f_{m_i}\le 2^{-\epsilon(g-1)j}c_{N-v+j}^{1-\epsilon}.
```
The quantity $`2^{-v}c_{N-v}^{1-\epsilon}`$ still decreases in $`v`$. Thus in summing the patterns for $`v\ge k`$ the total is bounded by
```math
 3\,2^{-k} c_{N-k}^{1-\epsilon}
  \big(1+2^{(1-\epsilon(g-1))/2}\big)^N .
```
Here each boundary pair contributes the weight $`2^{1-\epsilon(g-1)}`$ per run, and the factor three includes the all-contact pattern. Choose $`\epsilon=C\ln(eg)/g`$ so that the base in parentheses is at most $`1+g^{-3}`$ for large $`g`$. At $`N=2n`$, $`k=n`$ the additional logarithmic cost $`2n/g^3`$ is $`O(H_2(n)\ln(eg)/g)`$ by (1). This proves (4).

The logarithmic moment limit alone loses this distinction. When $`G\to\infty`$, for fixed $`t\ge0`$ one has $`N^{-1}\ln\mathbb E e^{tV_N}\to\max(0,t-\ln2)`$ by summing (2), using $`c_{N-k}\le1`$, and testing both the constant lower bound one and the all-contact event. At $`y=2`$ and $`N=n`$ the binary map is injective, so $`V_n`$ only takes the values $`0,n`$, and $`g\to\infty`$ as well. This gives the same logarithmic moment limit with a different interior contact tail.

At the critical weight there is an exponential improvement in the dependence on $`g`$. For $`2\le g\le N`$,
```math
 (1+2\cdot 4^{-g})^{\lfloor N/g\rfloor}\le\mathbb E 2^{V_N}
       \le 2(1+2^{1-g/2})^N+2.
```
For the upper bound the exact mass at a proper pattern with $`j`$ runs, multiplied by $`2^v`$, is at most $`(2^{2-g})^j`$. Sum over its boundary edges and include the two constant patterns. For the lower bound require a return to zero between successive blocks of $`g`$ stages. On each block allow all bits to coincide, contributing one after weighting, or a strict excursion of length $`g`$, contributing $`2f_g\ge2\cdot4^{-g}`$. A shortest signed relation supplies such an excursion, since an earlier vanishing partial sum would give a shorter relation. Keep the remaining bits equal. The probability weight factors over the blocks.

Exact enumeration at 586 choices of prime, multiplier and width, with $`p\le23`$, $`N\le8`$ and $`y^N\ne1`$, verified both the unrestricted and the strict-return probabilities for 34,914 nonempty contact patterns. The finite upper and lower counting bounds passed at all 2,578 tested thresholds.

For a larger example, $`p=10009`$, $`y=7076`$ has order $`556`$, $`n=13`$ and $`g=6`$. Exact convolution gives $`c_{13}=10615/8388608`$. The first-return coefficient formula gives $`\Pr(V_{26}\ge13)=19069/8589934592`$, about $`14.37`$ times the single-block lower bound $`2^{-13}c_{13}`$.
