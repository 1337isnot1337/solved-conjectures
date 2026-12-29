# When disjoint repairs force slow growth of binary sums

Let $`p`$ be an odd prime, $`x\in\mathbb F_p^\times`$ and $`X_m=\sum_{i=0}^{m-1}B_i x^i`$ for independent fair bits. Write $`h_m=H(X_m)`$ in nats, $`Y_m=|\mathrm{supp}(X_m)|`$, and $`h_0=0`$. The fraction of all words participating in a repair of the first bit matters in addition to the existence of a signed representation. The total of these fractions on disjoint sets detects subexponential growth at the original mark.

For $`A\subseteq\{1,\ldots,m-1\}`$ let $`\nu_A`$ be the binary sum law on $`A`$. Put
```math
 \rho(A)=\sum_{z\in\mathbb F_p}\min\{\nu_A(z),\nu_A(z+1)\},\qquad
 R_m=\max_{\mathcal A}\sum_{A\in\mathcal A}\rho(A).
```
The maximum is over families of pairwise disjoint subsets of the other sites. The empty family has total zero. In the cube on $`\{0\}\cup A`$, the maximum fraction covered by pairs with opposite first bits and equal sums is exactly $`\rho(A)`$: at each possible sum pair the two bit classes up to their smaller size. For $`1\le m\le n`$ and any disjoint family of total $`R>0`$,
```math
 h_m-h_{m-1}\le\min\!\left\{\ln2,\frac{1-e^{-2R/3}}{2R/3}\right\},
 \qquad
 \frac{h_n}{n}\le \frac{m-1}{n}\ln2+\frac{3}{2R}.                       \tag{1}
```
If every bin $`A`$ has $`2^{|A|}<p`$, one can replace $`2R/3`$ by $`R`$, and $`3/(2R)`$ by $`1/R`$. This applies throughout $`m\le n=\lceil\log_2 p\rceil`$.

## Extracting independent copies of the same jump

Fix a bin $`A`$, with $`N=2^{|A|}`$ equally likely words. For each $`z`$, match the bin words of value $`z`$ one-to-one with words of value $`z+1`$ up to the smaller class size. Orient edges from the former to the latter. There are $`N\rho(A)`$ edges and every vertex has at most one incoming and one outgoing edge. Each component is a path or a directed cycle. Alternating edges in a path cover at least as many vertices as its edge count. In a cycle of length $`l`$ they cover at least $`l-1\ge2l/3`$ vertices, since $`l`$ is a positive multiple of $`p\ge3`$. No cycle can occur when $`N<p`$. These disjoint pairs and the remaining singletons partition all bin words. A word chosen in a pair is uniform on its two endpoints, whose sums differ by one.

Use this partition independently in every bin. Conditional on the chosen pairs or singletons and the bits outside the bins other than the first bit, the endpoint, up to a known translate, is the sum modulo $`p`$ of the first fair bit and $`T`$ more independent fair bits. Here $`T`$ is a sum of independent Bernoulli indicators of means $`\delta_i\ge2\rho(A_i)/3`$. All conditioning information is independent of the first bit. Observing it can only increase the mutual information about that bit, and passing from an ordinary integer sum to its residue can only decrease it.

In an integer sum $`Z`$ of $`t+1`$ fair bits the posterior probability of one for its first bit is $`Z/(t+1)`$. The relative entropy of $`\mathrm{Bern}(v)`$ from $`\mathrm{Bern}(1/2)`$ is at most its chi-squared divergence $`4(v-1/2)^2`$. The variance of the binomial sum therefore bounds this mutual information by $`1/(t+1)`$. If $`\Lambda=\sum_i\delta_i>0`$, then
```math
 \mathbb E\frac1{T+1}
   =\int_0^1\prod_i(1-\delta_i(1-z))\,dz
   \le\frac{1-e^{-\Lambda}}{\Lambda}.                                   \tag{2}
```
The function on the right is decreasing. The actual first-bit information is $`h_m-h_{m-1}`$ because the other $`m-1`$ powers are a nonzero dilate of the initial $`m-1`$ powers. This information decreases with $`m`$ by independent convolution. Bound the first $`m-1`$ entropy increments by $`\ln2`$ and all later increments by (2) to obtain (1).

## An equivalence at the original width

Along any sequence $`(p,x,n)`$ with $`n\to\infty`$, the following conditions are equivalent.

1. $`\ln Y_n/n\to0`$.
2. $`h_n/n\to0`$.
3. There exist widths $`m=o(n)`$ for which $`R_m\to\infty`$.

Indeed $`h_n\le\ln Y_n`$. Conversely, let $`b`$ be the largest number of sites whose binary sums are distinct. Conditioning on the other bits gives $`b\ln2\le h_n`$. Among lexicographically least representatives of all endpoints, any shattered set of sites must be dissociated: an equality between two different patterns on it would permit replacing the larger pattern by the smaller one with all outside bits fixed. Sauer–Shelah gives $`Y_n\le\sum_{j\le b}\binom nj`$; if $`b=o(n)`$ the logarithm of this bound is $`o(n)`$. [Finite subset-sum rank argument](growth-between-consecutive-layers-of-prime-cycle-subset-sums.md)

To obtain the short prefix from small entropy, take $`m=\lceil\sqrt{n h_n}\rceil`$ whenever $`h_n/n\to0`$. Then $`m=o(n)`$ and $`u_m=h_m/m\le\sqrt{h_n/n}`$. For $`u_m\le1/3072`$ the disjoint repair theorem applied to the first bit supplies $`r=\lfloor1/(1536u_m)\rfloor`$ disjoint bins, each matched on at least half the words of its augmented cube. It follows that $`R_m\ge1/(6144u_m)`$. The bins can each be taken to have at most $`\lfloor m/r\rfloor\le3072h_m`$ sites. In the opposite direction (1) applies to the same scalar $`x`$ and proves the implication from the third condition to the second. [Disjoint repair theorem (9)](how-slow-binary-growth-can-pass-every-local-independence-test.md#disjoint-ways-to-change-prescribed-bits-while-keeping-the-endpoint)

## A prescribed testing scale across primes

Fix $`C>0`$, $`0<a<1/2`$ and any prescribed integers $`m(p)\to\infty`$ with $`m(p)=o(\ln p)`$. Lehmer's conjecture is equivalent to the existence of a finite $`K`$ such that, on a relative-density-one set of primes, every $`x`$ of multiplicative order greater than $`p^a`$ satisfies $`R_{m(p)}(x)\le K`$.

Under Lehmer the observed-atom theorem gives $`h_n\ge c_C n`$ at $`n=\lceil C\ln p\rceil`$ for every sufficiently large prime and every mark of the stated order. Apply (1) with $`m=m(p)`$ to bound $`R_m`$ uniformly. [Observed-atom lifting theorem](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

If Lehmer fails, fix an arbitrarily small positive $`\delta`$ and choose a nontorsion algebraic unit $`\alpha`$ with $`\ln M(\alpha)<\delta`$. For every reduction $`x`$ of this fixed unit, the archimedean lattice box gives $`\ln Y_m(x)\le m\ln M(\alpha)+O_\alpha(\ln(2+m))`$. At all sufficiently large primes with such a reduction we have $`u_m<2\delta`$, hence $`R_m\ge1/(12288\delta)`$ when $`2\delta\le1/3072`$. A positive proportion of primes in each large dyad split completely in a fixed normal closure of $`\mathbb Q(\alpha)`$. Those with any reduction of order at most $`(2X)^a`$ divide the product of the norms of $`\alpha^j-1`$ over $`j\le(2X)^a`$, of total logarithm $`O_\alpha(X^{2a})`$, which deletes $`o(X/\ln X)`$ dyadic primes. Thus each proposed bound $`K`$ fails on a positive dyadic proportion that may depend on $`K`$. The source and the witnessing primes can depend on the prescribed scale; for an individual slow sequence the preceding equivalence selects its short prefix after observing its entropy.
