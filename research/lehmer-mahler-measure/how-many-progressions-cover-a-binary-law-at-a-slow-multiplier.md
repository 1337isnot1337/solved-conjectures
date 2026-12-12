# How many progressions cover a binary law at a slow multiplier

Let $`A`$ be the binary endpoint set of the first $`n`$ powers of $`x`$ at a prime $`p`$, and let $`W`$ be the endpoint for independent fair bits. Assume $`x`$ is the reduction of a nontorsion algebraic unit $`\alpha`$ of degree $`d\le n`$ and logarithmic Mahler measure $`H`$. Write $`Q=\ln p`$ and $`T=nH`$. A progression of rank at most $`r`$ and parameter volume at most $`V`$ is a translate of a set of sums of integer multiples of $`r`$ directions, with respective positive interval lengths whose product is at most $`V`$. Allow lengths one and repeated residues. Let $`P_{K,r,V}`$ be the largest probability captured by a union of at most $`K`$ such progressions, and $`N_{r,V}`$ the least number required to cover the entire support.

In the regime $`n\asymp Q`$, $`H\to0`$, $`d\ln(2n)=o(T)`$, for every reducing prime and every $`0\le r\le d`$, $`1\le K\le p`$ and $`1\le V`$ with $`\ln V=o(Q)`$,
```math
 \begin{aligned}
 B &= \min\{\ln V,(r/d)T\},
 \\ \ln N_{r,V} &= T-B+o(T),
 \\ -\ln P_{K,r,V}&=(T-B-\ln K)_++o(T).
 \end{aligned}                                                         \tag{1}
```
The errors hold along every sequence satisfying the displayed assumptions. The upper cover can use translations of a single progression. Its directions and lengths may be chosen independently of the requested probability and list size $`K`$. In particular, keeping a fraction $`r/d`$ of the coordinates of a sufficiently large box costs $`(1-r/d)T+o(T)`$ in the log number of translates, even for full coverage of the ordinary endpoints. If the box is smaller, its parameter volume determines the cost. Each choice in the lower bound may use different directions, chosen after inspecting the entire endpoint distribution.

The moving regime would arise if Lehmer's conjecture failed, by taking sufficiently large reducing primes for each successive unit. The estimates below are unconditional finite inequalities. A fixed-source version further down gives two-sided bounds up to constants for actual Salem numbers.

## A rectangular cover in integral coordinates

Embed the order $`O=\mathbb Z[\alpha]`$ in the real lines and complex planes of its embeddings, using one plane per conjugate pair. Scale each coordinate by $`\max(1,|\sigma\alpha|)^{-(n-1)}`$, and denote the scaled order by $`\Gamma`$. The native endpoints belong to the Euclidean ball of radius $`n\sqrt d`$. Choose independent Euclidean dual rows $`f_1,\ldots,f_d\in\Gamma^*`$ by Minkowski's second theorem. If $`D_P`$ is the absolute power-basis discriminant and $`d_2`$ the number of complex pairs, then
```math
 \det\Gamma^*=2^{d_2}e^{(n-1)H}/\sqrt{D_P},\qquad
 \prod_i\|f_i\|\le(C\sqrt d)^d\det\Gamma^* .                             \tag{2}
```
There is also an individual length lower bound. Before scaling, an integral real linear form comes from a trace against an element of $`O^\vee=P'(\alpha)^{-1}O`$, where $`P`$ is the monic minimal polynomial. This dual formula follows, for instance, by Lagrange interpolation: the trace of $`g(\alpha)/P'(\alpha)`$ equals the leading degree-$`d-1`$ coefficient of the degree-below-$`d`$ representative of $`g`$, and the two lattices have matching index by the discriminant. The product of embedding absolute values of a nonzero element in the dual is at least $`D_P^{-1}`$. Passing to a Euclidean linear form multiplies the modulus of each complex component by two; undoing the primal scaling multiplies the product by $`e^{(n-1)H}`$. Every nonzero dual row therefore has length at least $`(e^{(n-1)H}/D_P)^{1/d}`$. Hadamard's bound on the power-basis Vandermonde gives $`D_P\le d^d e^{2(d-1)H}`$, using a row scaling by $`\max(1,|\sigma\alpha|)^{-(d-1)}`$.

The integer coordinates $`f_i(y)`$ on the scaled binary endpoints lie in intervals of lengths $`L_i=1+2\lfloor n\sqrt d\,\|f_i\|\rfloor`$. For $`H\le1`$ the bounds just proved imply
```math
         \sum_i\left|\ln L_i-T/d\right|\le C d\ln(2nd).                 \tag{3}
```
Indeed $`\|f_i\|\ge e^{T/d}/(C d)`$, giving total negative deviations at most $`O(d\ln(2d))`$. Also $`n\sqrt d\,\|f_i\|\ge1`$ since the first $`d`$ powers span, lie in that ball, and the row has a nonzero integer pairing with one of them. Thus (2) bounds the sum of the log lengths by $`T+O(d\ln(2nd))`$, giving (3). The row sublattice has index at most $`(C\sqrt d)^d`$ in the dual, by (2). If $`p`$ exceeds this bound, reduction $`O\to\mathbb F_p`$ is a linear combination over the field of the row coordinates, by invertibility of the integer coordinate matrix modulo $`p`$. The assumption on $`p`$ holds eventually in (1).

Allow any $`r`$ of the coordinates to vary. Give them integer interval widths $`1\le w_i\le L_i`$ with product at most $`V`$ and at least half of $`\min(V,\prod_{i\le r} L_i)`$ after reordering. One obtains such widths by filling full coordinates until the first truncation and rounding the remaining capacity down. For $`r=0`$ use the empty product one. Split these $`r`$ intervals into pieces of those widths and the rest into singletons, extending the last piece to full width if needed. After modular evaluation this covers the entire binary set by translates of one rank-$`r`$ progression. The number of tiles is at most $`2^r\prod_iL_i/\prod_{i\le r}w_i`$. Thus its logarithm is at most $`T-B+O(d\ln(2nd))`$ by (3).

## The mass of a list chosen after seeing the endpoints

For a single progression the previously proved slice bound gives $`-\ln P_{1,r,V}\ge T[1-r/d-(\ln V)/Q-o(1)]_+`$. The same norm and packing proof, or that bound with $`r=0,V=1`$, gives maximum atom at most $`\exp[-T+o(T)]`$. A progression contains at most $`V`$ distinct endpoints, giving the complementary bound $`-\ln P_{1,r,V}\ge T-\ln V-o(T)`$. In the regime of (1) these imply $`P_{1,r,V}\le\exp[-T+B+o(T)]`$. For the singleton application the proof applies directly to a zero-dimensional affine slice. [Progression slice estimate (2a)](the-rank-and-volume-of-a-progression-capturing-binary-power-sums.md#how-much-of-the-native-dimension-survives-in-the-progression) · [Native peak estimate](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md)

Summing the one-progression bound gives the lower bound on the number for full coverage and the upper bound on captured mass. For the other direction assign each endpoint to one of its covering tiles. Of $`N`$ tiles, the $`K`$ with the largest assigned probabilities carry at least $`\min(1,K/N)`$ in total. The full cover just constructed now gives both formulas in (1).

## Fixed Salem numbers and full support

Fix $`\alpha`$ equal to the golden ratio or any Salem number below the plastic number. For $`d\le n`$ put $`V_0=e^{nH}n^u`$, where $`u`$ is the number of neutral conjugates with multiplicity. For every sufficiently large reducing prime with $`p/V_0`$ sufficiently large, there is $`c_\alpha>0`$ such that for $`1\le V\le c_\alpha(p/V_0)^{1/d}`$ and $`0\le r\le d`$,
```math
       N_{r,V}\asymp_\alpha \frac{V_0}{\min(V,V_0^{r/d})}.               \tag{4}
```
Moreover the maximum number of distinct support elements in a union of $`K`$ such progressions is comparable to $`\min(V_0,K\min(V,V_0^{r/d}))`$. These are cardinality assertions for genuine binary sums. They require no assumptions on their individual probabilities.

For this claim divide each embedding by $`s_\sigma=\sum_{i=0}^{n-1}|\sigma\alpha|^i`$. The product of the divisors with multiplicity is comparable to $`V_0`$ with constants depending only on $`\alpha`$. All binary endpoints lie in a fixed ball. Any nonzero native endpoint difference has algebraic norm at most $`C_\alpha V_0`$ and thus remains nonzero at the indicated prime. There are $`\asymp_\alpha V_0`$ distinct native endpoints, by the small Salem support theorem, or the words with no consecutive ones at the golden ratio together with norm packing. [Native support bound](how-many-binary-subset-sums-does-a-small-salem-number-have.md)

The scaled lattice has shortest nonzero vector of length $`\gg_\alpha V_0^{-1/d}`$ by the norm. Applying the dual norm proof of (3) in this scaling gives row lengths $`\gg_\alpha V_0^{1/d}`$ and product $`\ll_\alpha V_0`$. Since $`d`$ is fixed each chosen row has length $`\asymp_\alpha V_0^{1/d}`$. The entire rectangle has side lengths comparable to this same number, and the tile argument gives the upper cover in (4).

Conversely, suppose the points retained by a progression span a native affine space of dimension $`t>r`$. Take $`t`$ independent endpoint differences from one anchor. For integer digits between zero and $`U=\lfloor c'_{\alpha}(p/V_0)^{1/d}\rfloor`$, all their combinations give distinct residues. A nonzero difference of such combinations has algebraic norm at most $`(t U)^d\prod_\sigma s_\sigma\lt p`$ on choosing $`c'_{\alpha}`$ sufficiently small. But these combinations lie in a rank-$`r`$ box of volume at most $`(2tU+1)^r V`$ by their parameter differences. This forces $`V\gg_\alpha U^{t-r}\gg_\alpha (p/V_0)^{1/d}`$, excluded by decreasing $`c_\alpha`$. A $`t`$-dimensional affine slice with $`t\le r`$ contains at most $`O_\alpha(V_0^{r/d})`$ of the separated native endpoints by packing in its induced Euclidean metric. It also contains at most $`V`$ retained endpoints when they are restricted to the progression. Summing this bound and selecting the largest tiles for counting measure gives (4) and its union assertion.

The dimension $`d`$ in (1) measures a specific obstruction to an inverse subset-sum argument. Along a hypothetical small-measure sequence in the stated regime, even optimally selected subpower progressions of rank $`r`$ require the calculated number of translates. The formula leaves the existence of such a sequence open.
