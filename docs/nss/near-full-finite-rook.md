# A finite rook proof of the quadratic lower bound

Let $`V(p)`$ be the number of distinct permanent values of binary circulants of prime order $`p`$. There are absolute constants $`c,c'>0`$ such that, for every sufficiently large prime $`p`$, $`V(p)\ge cp^2`$. Each integer row sum $`k`$ with

```math
 1-\frac1{8192}\;\le\;\frac{k}{p}\;\le\;1-\frac1{16384}
```

contributes at least $`c'p`$ values. The [written quadratic refinement](quadratic-refinement.md) gives the same overall bound and establishes the per-row bound throughout $`p/3\le k\le 2p/3`$ using the uniform permanent asymptotic. The argument here derives the permanent estimate needed for the near-full interval from finite rook coefficients. The quadratic count also implies $`V(p)/p\to\infty`$ along the primes, which disproves the [original conjecture](../../results/nemeth-seberry-shu/PROOF.md).

## The finite expansion

Let $`S\subseteq\mathbb Z/p\mathbb Z`$ have size $`k`$ in the stated interval. Write $`C=C_p(S)`$ for the matrix with $`C_{ij}=\mathbf 1_{\{j-i\in S\}}`$, $`D=C/k`$, and $`B=D-J_p`$, where every entry of $`J_p`$ is $`1/p`$. Set $`\rho=k/p`$, $`\eta=1/64`$, and $`\varepsilon=\eta^2=1/4096`$. The entries of $`B`$ are $`1/k-1/p`$ and $`-1/p`$. Each row and column sums to zero, and each absolute row or column sum is $`2(1-\rho)\le\varepsilon`$. Also $`|B_{ij}|\le 1/p`$ since $`k\ge p/2`$.

For degree $`m\ge0`$, let $`r_m`$ be the rook coefficient of $`B`$, the sum of products of entries over all placements of $`m`$ nonattacking rooks. Equivalently,

```math
 r_m=\frac{1}{m!}\sum_{\substack{x,y:[m]\to\mathbb Z/p\mathbb Z\\ x,y\,\mathrm{injective}}}
          \prod_{t=1}^m B_{x(t),y(t)}.
```

In the permanent of $`J_p+B`$, choose the $`m`$ entries contributed by $`B`$. Each placement extends to a permutation in $`(p-m)!`$ ways. The remaining entries contribute $`p^{-(p-m)}`$. Thus the normalized permanent is

```math
 P(S):=\frac{p^p}{p!}\mathop{\mathrm{per}}(D)
      =\sum_{m=0}^{p} w_{p,m}r_m,\qquad
 w_{p,m}=\frac{p^m(p-m)!}{p!}.
```

For an arbitrary labeling $`x:[m]\to\mathbb Z/p\mathbb Z`$, the matrix with entries $`\mathbf 1_{\{x(s)=x(t)\}}`$ has determinant one if $`x`$ is injective and zero otherwise. Expanding this determinant expresses the injectivity indicator as a signed sum over permutations $`\sigma`$ satisfying $`x\circ\sigma=x`$. Apply the same identity to $`y`$, using a permutation $`\tau`$. We obtain

```math
 r_m=\frac1{m!}\sum_{\sigma,\tau\in S_m}
   \mathop{\mathrm{sgn}}(\sigma)\mathop{\mathrm{sgn}}(\tau)H(\sigma,\tau),\qquad
 H(\sigma,\tau)=\sum_{\substack{x\circ\sigma=x\\y\circ\tau=y}}
                         \prod_{t=1}^m B_{x(t),y(t)}.
```

A fixed point of $`\sigma`$ leaves one label of $`x`$ free to vary in a single factor. Summing over it gives zero by the column sum condition. A fixed point of $`\tau`$ gives zero by the row sum condition. Therefore only derangements contribute.

## Bounds for the signed sum

Suppose the two derangements have $`a`$ and $`b`$ cycles and put $`d=m-a-b`$. Every cycle has length at least two, so $`d\ge0`$. Labels are constant on cycles. Fix all $`a`$ labels for $`x`$, and sum over the $`b`$ labels for $`y`$. For each cycle of $`\tau`$, choose one of its factors and use the absolute row sum to bound the sum over the cycle's label. Bound each other factor by $`1/p`$. This gives $`|H(\sigma,\tau)|\le p^{-d}\varepsilon^b`$. Reversing the roles of the labels gives the same bound with $`\varepsilon^a`$. Since $`\varepsilon=\eta^2`$,

```math
 |H(\sigma,\tau)|\le p^{-d}\eta^{a+b}.
```

Let $`T(m,a)`$ count derangements with $`a`$ cycles. For $`a>0`$, order the cycles and choose their lengths $`j_1,\ldots,j_a\ge2`$ with sum $`m`$. For that list of lengths there are $`m!/\prod_i j_i`$ ways to form the ordered cycles, since each can be rotated in its written order. Dividing by $`a!`$, bounding each $`1/j_i`$ by $`1/2`$, and using at most $`2^m`$ compositions gives

```math
 T(m,a)\le\frac{m!}{a!}\,2^{-a}2^m.
```

The bound also holds when $`a=0`$, with the empty permutation counted in degree zero. For prescribed $`a,b`$, the number of permutation pairs divided by $`m!`$ is at most $`4^m m^d`$ when $`m>0`$. Indeed $`(a+b)!/(a!b!)\le2^{a+b}`$ and $`m!/(a+b)!\le m^d`$. The resulting absolute contribution is bounded by

```math
 4^m(m/p)^d\eta^{m-d}.
```

Let $`b_m`$ be the contribution of $`d=0`$, including $`b_0=1`$. Only two partitions entirely into pairs can have $`d=0`$, so $`b_m=0`$ in odd degree. In even degree the signs cancel and there is only one possible group of cycle counts, $`a=b=m/2`$. The previous estimate gives $`|b_m|\le16^{-m}`$. For $`m\le p/64`$ and $`d\ge1`$, the group bound is at most $`64(m/p)16^{-m}`$ by using $`m/p\le\eta`$ on $`d-1`$ factors. There are at most $`(m+1)^2`$ groups, which yields

```math
 |r_m-b_m|\le(m+1)^2\frac{64m}{p}\,16^{-m}
 \qquad(m\le p/64).
```

## Evaluation of the pairing terms

Put $`\zeta=e^{2\pi i/p}`$ and let $`\lambda_0=0`$ and $`\lambda_\ell=k^{-1}\sum_{s\in S}\zeta^{\ell s}`$ for $`\ell\ne0`$. Then $`\lambda_{-\ell}=\overline{\lambda_\ell}`$ and Fourier inversion gives

```math
 B_{ij}=\frac1p\sum_{\ell\ne0}\lambda_\ell\zeta^{\ell(i-j)}.
```

In a contraction indexed by two pairings of $`2r`$ edges, assign a frequency to each edge by expanding this formula. Summing over the common label of the two edges in a pair gives zero unless their frequencies are opposite, in which case the sum is $`p`$. This applies to each row pair and each column pair. The $`2r`$ resulting factors of $`p`$ cancel the $`p^{-2r}`$ in the expansion.

Since $`p`$ is odd, every nonzero frequency belongs to a pair $`\{\ell,-\ell\}`$ of distinct frequencies. For an assignment with multiplicities $`r_c`$ of **each sign** of pair $`c`$, the number of compatible row pairings is $`\prod_c r_c!`$. Each pairing is a family of bijections between the two sign classes. The column pairings give the same factor independently. A frequency assignment with unequal sign multiplicities contributes zero. For each fixed multiplicity list $`(r_c)_c`$ with sum $`r`$, the number of assignments is $`(2r)!/\prod_c (r_c!)^2`$, canceling the two factorial factors and the normalization by $`(2r)!`$. Consequently

```math
 b_{2r}=\sum_{\substack{r_c\ge0\\\sum_c r_c=r}}\prod_c |\lambda_c|^{2r_c},
```

where $`\lambda_c`$ uses either representative of the pair. The Lean proof fixes one pairing first and counts the second pairing by permutations inside the frequency classes. This gives the same coefficient identity.

Every $`|\lambda_\ell|`$ is at most $`\varepsilon`$ by the absolute row sum of $`B`$. The scalar geometric series therefore give

```math
 \sum_{m\ge0}b_m
   =\prod_c (1-|\lambda_c|^2)^{-1}
   =\det(I-B^TB)^{-1/2}
   =:\Delta(S).
```

The determinant equality follows by Fourier diagonalization and pairing conjugate frequencies. Each factor of the product is at least one.

## The uniform error and its logarithm

For $`m\le p/64`$, the factorial weight is the product of $`p/(p-j)`$ for $`0\le j<m`$. Each factor is between one and two. Telescoping the product and using $`p/(p-j)-1\le2j/p`$ gives $`w_{p,m}-1\le (2m^2/p)2^m`$. Together with the previous bounds this shows

```math
 |w_{p,m}r_m-b_m|
 \le \frac{66(m+1)^4}{p}\,8^{-m}
 \qquad(m\le p/64).
```

For $`p/64\lt m\le p`$, choose the $`m`$ rows of a rook placement and use the absolute row sums, allowing all assignments of columns for the upper bound. Then $`|r_m|\le\binom pm\varepsilon^m`$, so

```math
 |w_{p,m}r_m|\le\frac{(p\varepsilon)^m}{m!}
   \le\left(\frac{4p\varepsilon}{m}\right)^m\le16^{-m}.
```

The middle inequality uses $`m^m/m!\le e^m\lt4^m`$, from the exponential series. The tail of $`b_m`$ has the same geometric bound at every degree beyond $`p/64`$. Since $`1\le64m/p`$ for every such degree and $`\sum_{m\ge0}m16^{-m}`$ converges, both tails sum to $`O(p^{-1})`$. The low-degree bound is summable as well. Hence $`P(S)=\Delta(S)+O(p^{-1})`$ uniformly over every support of every row sum in the interval. Since $`\Delta(S)\ge1`$, both quantities are at least $`1/2`$ for sufficiently large $`p`$. The logarithm has derivative at most two on this range, giving

```math
 \log P(S)=\log\Delta(S)+O(p^{-1}).
```

## A fixed gap and small changes under exchanges

For each $`k`$, use two amplitudes $`a_0=1/262144`$ and $`a_1=1/131072`$. Independently include residue $`s`$ with probability $`\rho+2a\cos(2\pi s/p)`$. These probabilities lie in $`[0,1]`$ on the indicated ranges. The expected unnormalized Fourier coefficients are $`k`$ at zero, $`pa`$ at $`1,-1`$, and zero elsewhere. Hoeffding's bound on the real and imaginary parts, followed by a union bound, gives a realization within $`O(\sqrt{p\log p})`$ of these means simultaneously. Repair its size to $`k`$ by at most that many membership changes. Each change alters every coefficient by at most one. After division by $`k`$, the first two nonzero modes are $`a/\rho+o(1)`$ and all other nonzero modes are $`o(1)`$, uniformly.

Parseval gives $`\sum_\ell |\lambda_\ell|^2=1/\rho-1`$ for every support of size $`k`$. Put $`h(x)=-\log(1-x)-x`$. The determinant formula becomes

```math
 \log\Delta(S)=\frac12(\rho^{-1}-1)+\frac12\sum_\ell h(|\lambda_\ell|^2).
```

Since $`h(x)=O(x^2)`$ for $`0\le x\le1/4`$, the sum over the other modes is $`o(1)`$. In fact the sum of their fourth powers is bounded by their largest squared modulus times the Parseval sum. The sampled endpoints therefore have determinant log profiles $`\tfrac12(\rho^{-1}-1)+h((a_j/\rho)^2)+o(1)`$. The derivative $`h'(x)=x/(1-x)`$ is strictly positive for $`0\lt x\lt1`$. The difference of the two profiles has a positive minimum on the closed density interval. The uniform logarithmic estimate then gives two supports of each size $`k`$ whose $`\log P`$ values differ by at least a fixed positive constant $`g`$ for all sufficiently large $`p`$.

Exchanging one residue of a support for another changes each $`\lambda_\ell`$ by at most $`2/k`$. The Parseval term is fixed at size $`k`$. For $`x,y\in[0,1/4]`$, the derivative bound gives $`|h(x)-h(y)|\le2\max(x,y)|x-y|`$. Applying this with the squared moduli before and after the exchange gives $`|x-y|\le2/k`$, because the sum of the two moduli is at most one. Summing and applying Parseval bounds the change of $`\log\Delta`$ by $`(4/k)(p/k-1)\le24/p`$. The uniform log error therefore bounds the change of $`\log P`$ in one exchange by $`L/p`$ for an absolute $`L>0`$.

Connect the two endpoint supports by exchanging a residue outside the target for one in the target until the target is reached. For each threshold between the endpoint values, the first support on the path attaining or exceeding it has $`\log P`$ within $`L/p`$ above the threshold. Thresholds spaced $`2L/p`$ apart give at least $`\lfloor gp/(2L)\rfloor`$ distinct values for each $`k`$. Normalization is a fixed positive factor on that row size, so these give distinct permanents. The congruence $`\mathop{\mathrm{per}}C_p(S)\equiv k\pmod p`$ separates the values from different row sums. For sufficiently large $`p`$ the interval contains at least $`p/32768`$ integer row sums, proving the quadratic bound.

## Lean correspondence

- The finite expansion, signed inclusion-exclusion, and contraction bounds are in [RookCoefficients](../../lean/Conjectures/NemethSeberryShuRookCoefficients.lean), [RookInclusionExclusion](../../lean/Conjectures/NemethSeberryShuRookInclusionExclusion.lean), and [RookContractionBound](../../lean/Conjectures/NemethSeberryShuRookContractionBound.lean).
- The permutation count and low-degree estimates are in [RookCycleCount](../../lean/Conjectures/NemethSeberryShuRookCycleCount.lean), [RookComparison](../../lean/Conjectures/NemethSeberryShuRookComparison.lean), and [RookRateBounds](../../lean/Conjectures/NemethSeberryShuRookRateBounds.lean).
- The exact even and odd coefficient identities are `pairingRookCoefficient_even` and `pairingRookCoefficient_odd`. The geometric summation is `hasSum_pairingRookCoefficient`. [PairCoefficient](../../lean/Conjectures/NemethSeberryShuAlternativePairCoefficient.lean), [PairingGeometricSeries](../../lean/Conjectures/NemethSeberryShuPairingGeometricSeries.lean).
- The near-full endpoint separation, logarithm estimate, exchange bound, and reductions to counting are in [NearFull](../../lean/Conjectures/NemethSeberryShuNearFull.lean), [NearFullCountingPrefactor](../../lean/Conjectures/NemethSeberryShuNearFullCountingPrefactor.lean), [SwapLipschitz](../../lean/Conjectures/NemethSeberryShuSwapLipschitz.lean), [ExchangeCount](../../lean/Conjectures/NemethSeberryShuExchangeCount.lean), and [NearFullCounting](../../lean/Conjectures/NemethSeberryShuNearFullCounting.lean).
