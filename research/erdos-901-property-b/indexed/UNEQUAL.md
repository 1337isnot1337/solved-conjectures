# Unequal list lengths and covers on a prescribed palette

OpenAI Codex and Cinna Davis, 26 December 2026

We use the shuffle and cover from Section 2 and the block construction from Section 3 of *Indexed list obstructions on a common palette of optimal order*. A bound with the palette size as a parameter lets the two sides have different list lengths.

Let $`A`$ consist of $`a`$-sets and $`B`$ of $`b`$-sets, for arbitrary positive integers $`a,b`$. Set $`K=\max(a,b)`$ and $`h=\lceil\log_2 K\rceil`$. As before, inseparability means that for every red-blue coloring there is a red member of $`A`$ or a blue member of $`B`$.

**Theorem.** For every fixed $`\gamma>0`$, all sufficiently large $`K`$ and every rational $`0\lt z\lt1`$ there are indexed inseparable families with

```math
 |A|\le z^{-a}K^{O_\gamma(1)},\qquad
 |B|\le (1-z)^{-b}K^{O_\gamma(1)}
```

on a common palette of order

```math
 a+b+\frac{ab}{\log K}.
```

The constants are uniform in the rank ratio and the bias. Deterministic setup costs $`2^{O_\gamma(K^\gamma)}`$ bit operations plus polynomial work in $`K`$ and the encoding length of $`z`$. The retained tables and bit cost per indexed record are polynomial in $`K`$ for fixed $`\gamma`$. Repeats count. Conversely this order is necessary under the two count bounds for any real bias, without complexity restrictions.

This gives noncolorable list assignments on complete bipartite graphs with lists of size $`a`$ on one side and $`b`$ on the other. It concerns the palette needed to realize prescribed bounds on the two part sizes. Alon, Cambie and Kang study asymmetric list sizes and part-size thresholds in <https://arxiv.org/abs/2004.07457>. Zhu <https://arxiv.org/abs/2008.06040> treats the case of a fixed list size on one side. The short tables used here build on Goyal <https://doi.org/10.5281/zenodo.25143688>.

## Necessity

An inseparable pair requires $`N\ge a+b-1`$, since otherwise one could color at most $`a-1`$ points red and at most $`b-1`$ blue. Write $`d_j=(j-1)/2`$. Suppose first that $`z\le1/2`$. Choose a uniform red set of size

```math
 R=\lfloor zN+(1-z)d_a-zd_b\rfloor.
```

The unrounded size is a convex combination of $`d_a`$ and $`N-d_b`$. For a fixed $`a`$-set with positive red probability, the logarithm of the probability relative to $`z^a`$ is at most

```math
 \frac{R-zN-(1-z)d_a}{z}\sum_{j=0}^{a-1}\frac1{N-j}
 \le -d_b a/N.
```

This follows by the weighted mean argument of Section 1. For a fixed $`b`$-set, blue has log ratio at most $`(-d_a+2)\sum_{j=0}^{b-1}1/(N-j)`$. If $`m=\min(a,b)>5`$, summing and using symmetry gives

```math
 |A|z^a+|B|(1-z)^b\ge\exp\left(\frac{(m-5)K}{2N}\right).
```

For $`m\ge10`$ this gives the required product term. Otherwise the linear bound suffices.

## Sufficiency from a density estimate

We will prove the following lemma. Fix $`P\ge3`$ and $`\gamma>0`$. There are constants $`A_0,D`$ depending only on them. Let $`1\le n\le K`$, take a power of two $`N\le K^P`$, and let $`0\lt s\le1`$ be rational with $`sN\ge A_0 n`$. Every target of density at least $`s`$ on these $`N`$ points contains an $`n`$-set in a deterministic indexed list of length at most

```math
 s^{-n} K^D \exp\left(D\frac{(1-s)n^2}{sN}\right). \qquad (1)
```

The same setup, table and query bounds hold with $`s`$ as the input density and with constants allowed to depend on $`P`$. The proof uses the same symbol for a density and its threshold. On a ground set of size $`V`$ the required number of marks is always the ceiling of the density times $`V`$.

To apply the lemma, let $`P=3`$. Fix an integer $`C\ge\max(2A_0,D)`$ and take $`N`$ the least power of two at least $`4C(a+b+ab/h)`$. This is at most $`K^3`$ for large $`K`$. Put

```math
 s=\frac{zN+Ca}{N+C(a+b)}.
```

Then $`sN\ge Ca/2`$, $`(1-s)N\ge Cb/2`$ and

```math
 s-z=\frac C N\big(a(1-s)-bs\big).
```

Use (1) at parameters $`(a,s)`$ and $`(b,1-s)`$. A coloring must reach at least one threshold. The first normalized count has log at most

```math
 D\ln K+D\frac{(1-s)a^2}{sN}-a\ln(s/z)
 \le D\ln K+C\frac{ab}N,
```

by $`\ln(s/z)\ge(s-z)/s`$. Interchanging the two sides gives the same bound for the other count. This proves the claimed polynomial overhead. The computation needs only polynomial work on the long rational to choose the initial thresholds.

### Comparison with unrestricted covers

There is a short probabilistic argument for the count in (1) if one drops the algorithmic requirements. Compare Theorem 13 of Alon, Cambie and Kang <https://arxiv.org/pdf/2004.07457#page=9> on approximate Steiner systems. For $`M=\lceil sN\rceil`$ the probability that a uniform $`n`$-set is contained in a fixed $`M`$-set is

```math
 \frac{\binom Mn}{\binom Nn}
 \ge s^n\prod_{j=0}^{n-1}\left(1-\frac{(1-s)j}{s(N-j)}\right)
 \ge s^n\exp\left(-O\left(\frac{(1-s)n^2}{sN}\right)\right).
```

The last step uses $`sN\ge4n`$. With $`2N`$ times the reciprocal probability, rounded up, independent samples miss some target with probability at most $`2^N e^{-2N}`$. This gives the required polynomial factor because $`N\le K^P`$. We now construct a list with short tables and efficient access at this scale.

## Proof of (1) for $`s\le 0.65`$

We may handle bounded $`n`$ by listing all $`n`$-subsets, as $`N\le K^P`$. All thresholds on $`n`$ below depend only on the fixed parameters. Write $`h_n=\lceil\log_2 n\rceil`$. Use the block proof of Section 3 with rank $`n`$, density $`s`$, and with the following choice of scale in place of $`ks/h`$,

```math
 x=\min\left(\frac{sN}{16n},\frac n{h_n}\right),\qquad
 \ell=\lfloor\log_2 x\rfloor .
```

Choose $`A_0`$ and the bounded-rank cutoff so that $`x`$ exceeds a sufficiently large constant. Let $`m`$ be the largest power of two at most $`n/(x\ell)`$, put $`r=n/m`$, $`c=\mathop{\mathrm{up}}(\max(1,16/(sr)))`$, $`u=cs`$ and $`L=N/(mc)`$. We have $`x\ell\le r\lt2x\ell`$, $`16/r\le u\le0.65`$, $`L\ge16xr/u`$. The powers of two divide exactly. The first permutation and projection still give $`M'=\lfloor(1-32/r)sN\rfloor`$ occupied labels.

For the second permutation call a block good if its count lies within $`\mu/4`$ of the mean $`\mu=M'/m`$. On other blocks $`a_i\le20(a_i-\mu)^2/\mu`$. Hence we can choose this permutation with total good count $`W\ge M'-20m\ge(1-40/r)sN`$, since $`sN/m\ge16xr`$. Rounding as before gives positive sizes in $`[r/2,4r/3]`$. The same $`\sigma_j=(1-50/r)uj/r`$ works, now at most $`0.65\cdot4/3`$ and at least $`1/j`$. The same inequalities give $`xr/(9u)\le B_j\le8xr/u\le L`$. Thus tiling is possible. If $`x=sN/(16n)`$ the number of tiles is bounded. Otherwise $`x=n/h_n`$, so $`m\le h_n/\ell=O(1)`$, and polynomially many tiles per block only cost a polynomial overall.

The product estimate and dynamic indexing of Section 3 give a count of at most $`s^{-n}K^{O(1)}\exp(O(m\ln r))`$. Here $`m\ln r=O(n/x)=O(h_n+n^2/(sN))`$. Since $`1-s\ge0.35`$, this proves (1). This part has its own fixed minimum threshold on $`sN/n`$, denoted $`A_1`$. We can increase the final $`A_0`$ independently below.

## Proof of (1) for $`s>0.65`$

The case $`s=1`$ needs one record. Write $`\delta=1-s>0`$, and choose fixed positive rational constants $`\eta\lt\min(1/4,\gamma/4)`$ and $`\alpha\lt\eta/4`$. Group points to lower the density. In the range of few missing points one fixed grouping suffices. Otherwise we need a short family of groupings, because losing a positive constant in the density per group would be too costly. We track the loss in terms of the actual palette size.

### Few missing points

Suppose $`n\delta\le n^\eta`$. Set $`X=\max(1,n\delta)`$, take $`L`$ to be the largest power of two at most $`n/(8X^2)`$, and put $`R=\lceil n/L\rceil`$. Group the points into $`V=N/L`$ groups of length $`L`$. At least a fraction $`\beta=1-\delta L`$ of the groups are entirely marked. We have $`\delta L\le1/8`$ and $`n\delta^2L\le1/8`$, so

```math
 -R\ln\beta\le R(\delta L+2\delta^2L^2)\le n\delta+O(1)\le -n\ln s+O(1).
```

Tile the groups into blocks of length $`v=\min(V,\mathop{\mathrm{up}}(8R^2))`$. Here $`V\ge8R`$ by taking $`A_0\ge16`$. Some block reaches density $`\beta`$. For a target of $`\lceil\beta v\rceil`$ marks a uniform $`R`$-set in that block succeeds with probability at least

```math
 \beta^R\prod_{j=0}^{R-1}
 \left(1-\frac{\delta L j}{\beta(v-j)}\right)
 \ge \beta^R\exp(-O(\delta L R^2/v)).
```

Each subtracted term is below $`1/2`$. The error is $`O(1+\delta n^2/N)`$ by the two cases for $`v`$ and $`R\le2n/L`$. Use the terminal greedy batches in Section 2 of *Indexed list obstructions on a common palette of optimal order*, using $`K`$ for rank accuracy, the exact binomial ratio for success and at most $`2^v`$ targets. The same table works in each block. Since $`v=O(n^{4\eta})`$, the time $`2^{O(v+\log K)}`$ suffices and the decoder is polynomial. Replace the $`R`$ selected groups by their points and trim to $`n`$. This proves (1) in this range.

### Many missing points

Now $`n\delta>n^\eta`$. Let $`L`$ be the largest power of two at most $`1/\delta`$, put $`R=\lceil n/L\rceil`$, and note

```math
 R\ge n^\eta,\qquad 1/4\le s^L\le e^{-1/2}.
```

Indeed $`1/2\lt\delta L\le1`$, and concavity gives $`\ln(1-\delta)\ge-2\delta\ln 2`$. Let $`U`$ be the largest power of two at most $`n^\alpha`$. Factor $`L`$ into a bounded number of powers of two $`u`$ between 2 and $`U`$, by splitting the exponent into pieces of length at most $`\log_2 U`$.

After a product $`b`$ of earlier factors there are $`V=N/b`$ current points. Put $`m=\lceil n/b\rceil`$. Initialize the required density $`y`$ by rounding $`s`$ down to a multiple of $`2^{-4h_n}`$. At factor $`u`$ replace $`b`$ by $`bu`$ and set

```math
 y'=y^u(1-1/m-16u^2/V). \qquad (2)
```

All factors in parentheses tend uniformly to one since $`m\ge n^\eta`$, $`V\ge n^\eta`$ and $`2\alpha\lt\eta`$. At every stage

```math
 0\le \ln(s^b/y)=O_\gamma(1/R+UL/N).
```

Indeed the initial log error grows by at most $`L`$. Each stage contributes at most $`(L/(bu))(2/m+32u^2/V)=O(L/n+UL/N)`$ even after amplification to the last stage. As $`UL/N\le U/(n/L)=o(1)`$, throughout the construction $`y\ge1/8`$ and at each step $`y^u\ge1/8`$. These bounds follow from the same propagated log estimate, before and after the loss in (2). The denominator in (2) uses $`O_P(\log K)`$ bits in addition to those for $`y^u`$. The initial rounding discards further input precision. Since the product of the powers is $`L\le n`$ and the number of stages is bounded, all these rationals need only $`O_{\gamma,P}(n\log K)`$ bits.

We need a polynomial-size family of partitions into $`u`$-sets so that each target of density $`y`$ leaves at least a fraction $`y'`$ of whole marked groups for some partition. Set $`l=U^3`$. It divides $`V`$ and is divisible by $`u`$, since $`V\ge n^\eta`$ and all are powers of two. A uniform permutation within a column of length $`l`$, split into successive $`u`$-sets, gives expected whole-group fraction

```math
 F(j)=\binom ju/\binom lu
```

when $`j`$ positions are marked. Use a common list of $`\lceil100(l+1)n^4\rceil`$ permutations whose mean fraction on every subset is at least $`F(j)-n^{-2}`$. To see this, start each subset at weight one and for a permutation with observed fraction $`Z`$ use multiplier $`1+(F(j)-Z)/(4n^2)`$. Choose the permutation minimizing the new total by exhaustive search. The expectation leaves the old total unchanged. Taking logs as in Section 2 bounds the loss by $`1/(4n^2)+4n^2l\ln2/(100(l+1)n^4)\lt n^{-2}`$. The search costs $`2^{O(l\log l)}`$ bit operations and the selected data are polynomial in $`n`$.

Before using a common permutation index on all columns, shuffle the $`V`$ points as in Section 2. Take a fixed integer $`d`$ with $`\alpha d>3`$, use $`2d`$-wise independent shifts and $`\lceil400d/\eta\rceil`$ rounds. The marginal error on at most $`2d`$ cells is at most $`n^{-100d}`$ by the same contraction. The seed space is polynomial in $`K`$ since $`V\le K^P`$.

Reduce a target to $`M=\lceil yV\rceil`$ marks and put $`v=M/V`$. For fully uniform shuffling the count $`S`$ of marks in one column satisfies

```math
 \mathbb E F(S)=\binom Mu/\binom Vu\ge y^u-u^2/V
```

by comparing sampling with and without replacement. The finite shuffle family preserves this expectation up to $`o(n^{-2})`$. Indeed let $`W=u(S/(vl)-1)`$. The hypergeometric moment proof in Section 2 gives $`\mathbb E|W|^{2d}=O_d((u^2/(vl))^d)=O_d(U^{-d})`$. The change in any moment through order $`2d`$ is at most $`n^{-100d}[u(1+1/v)]^{2d}`$ by expansion in cell indicators. The coefficients of $`F`$ as a polynomial in $`W`$ at degree $`j`$ are bounded by $`2^j/j!`$ by factoring out $`(vl-i)/(l-i)`$ in each factor for $`0\le i\lt u`$. The constant term is at most one and $`i/(vl)=o(1)`$. Its truncation through degree $`2d-1`$ differs from $`F`$ by $`O_d(|W|^{2d})`$, by the exponential series for $`|W|\le2`$ and the bound $`0\le F\le1`$ on all feasible integer counts outside. Comparing the truncated expectations proves the assertion.

Averaging over both choices therefore leaves at least $`y^u-u^2/V-n^{-2}-o(n^{-2})\ge y'`$ whole groups, as a fraction, since $`y^u\ge1/8`$ and $`m\le n`$. Enumerate all these choices at each stage. There are polynomially many complete sequences.

At the end $`V=N/L`$, $`1/8\le y\le e^{-1/2}\lt0.65`$, and $`yV\ge A_1R`$ by taking $`A_0\ge16A_1`$. Use the preceding sparse case with rank $`R`$ and this $`V`$. Expand the selected groups to $`LR`$ distinct original points and trim to $`n`$. We have

```math
 R\ln(s^L/y)=O_\gamma(1+RU L/N),\qquad
 R^2/V=O(\delta n^2/N).
```

Since $`U\le R`$ and $`s^L\ge1/4`$, the extra log loss in replacing $`y^{-R}`$ by $`s^{-n}`$ is $`O_\gamma(1+\delta n^2/N)`$. This proves (1). The fixed number of partition choices can be indexed by products. Each partition and its inverse are computable in polynomial time from its seed and local permutation. The search exponents satisfy $`4\eta\lt\gamma`$ and $`3\alpha\lt\gamma`$. Only initial rational comparisons and rounding need the original precision. This completes the proof.
