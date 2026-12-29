# Positive proportions of consecutive prime gaps

OpenAI Codex and Cinna Davis, 26 December 2026

[Erdős 5](https://www.erdosproblems.com/5) asks whether every nonnegative real number occurs as a limit of $`(p_{n+1}-p_n)/\log p_n`$. Our unconditional results force a positive proportion of gaps near a member of a finite list of differences. The member cannot be prescribed by that argument. Assuming ordinary Elliott–Halberstam, we obtain positive frequency in each prescribed open interval. The unconditional question remains open.

## Chains and exact gap sizes

Let $`m\ge 1`$ be an integer. Take $`N=4`$ if $`m=1`$ and $`N=8m^2`$ otherwise. Fix real numbers $`\beta_1\lt \dots\lt\beta_N`$ and $`\varepsilon>0`$. For every sufficiently large $`X`$, at least $`cX/\log X`$ starting primes give a chain $`p_n,\ldots,p_{n+m}`$ of consecutive primes in $`(X,2X]`$ for which some $`i_0\lt \dots\lt i_m`$ satisfy

```math
\left|\frac{p_{n+j}-p_n}{\log X}-(\beta_{i_j}-\beta_{i_0})\right|\lt\varepsilon
\qquad (1\le j\le m).
```

The constant $`c>0`$ depends only on the fixed data. The indices can change with the starting prime. Equally spaced locations give a positive proportion of runs of any fixed length in which each gap exceeds any fixed multiple of the logarithm of its starting prime.

We also count exact integer gap sizes. For each fixed $`T>0`$ and $`0\lt\eta\lt1`$, at least $`(1-\eta)T\log X/6`$ distinct integers up to $`T\log X`$ each occur as a gap at least $`c(T,\eta)X/(\log X)^2`$ times within $`(X,2X]`$ for every sufficiently large $`X`$. The qualifying integers can vary with $`X`$.

## Frequent gaps near prescribed multiples

Fix $`T>0`$. For every sufficiently large $`X`$ and every real $`2W_0\le d\le T\log X/3`$, a consecutive prime gap in $`(X,2X]`$ lies within an absolute constant $`W_0`$ of one of $`d,2d,3d`$. More generally, fix $`0\lt\eta\lt1`$ and take $`W_0(\eta)\le W\le\log X`$ and $`2W\le d\le T\log X/3`$. At least $`(1-\eta)W/2`$ distinct even sizes across those three radius-$`W`$ intervals each occur $`\gg_{T,\eta} XW^{k-2}/(\log X)^k`$ times, with $`k`$ absolute. The multiplier can vary. Erdős 5 remains open.

The proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/MULTIPLES.md> also gives common base sizes for integer dilations in separately prescribed dyadic intervals. The review at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/MULTIPLES-REVIEW.md> compares Hugejile Liang's earlier frequency estimates and the four-location results.

## Prescribed gaps under ordinary Elliott–Halberstam

Assume the ordinary Elliott–Halberstam conjecture for primes. Fix $`0<d_0<d_1`$ and $`C>0`$. In every sufficiently large block $`(X,2X]`$, at least $`cX/\log X`$ consecutive prime pairs have gap in $`(d_0\log X,d_1\log X)`$ and both flanking gaps greater than $`C\log X`$, for some $`c=c(d_0,d_1,C)>0`$. This gives all the limit points in Erdős 5 under that assumption. The unconditional question remains open. The proof and hypothesis comparison are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/EH.md>.

## How the proofs fit together

1. [Weighted chains](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/CHAINS.md) gives the first argument with five locations for one gap and $`8m^2+1`$ for longer chains. [Four locations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FOUR.md) sharpens the second factorial moment and gives the stated values of $`N`$.
2. [Admissible tuples](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/SUPERSATURATION.md) supplies the finite counting argument for the [integer frequencies](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FREQUENCIES.md).
3. [Limiting distributions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/DENSITY.md) proves positivity of the density almost everywhere on an initial interval which may depend on the weak limit. [Orders of large gaps](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/ORDERS.md) counts separated runs with specified order patterns.

The written reviews cover the [chain estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/CHAINS-REVIEW.md), [four-location improvement](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FOUR-REVIEW.md), [integer multiplicities](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/FREQUENCIES-REVIEW.md), [limiting laws](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/DENSITY-REVIEW.md) and [orders](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-5-prime-chains/ORDERS-REVIEW.md). None of these proofs has been formalized here.

[Merikoski](https://arxiv.org/abs/1811.03008) obtained four-location hitting for ordinary limit points. [Huang, Wang, Wu and Meng](https://arxiv.org/pdf/2611.37608v1#page=12) state the measurable four-point half-density bound. [Li and Ma](https://arxiv.org/pdf/2612.31565#page=13) give a lower Banach density bound for integer gaps occurring infinitely often. Our frequency bounds concern every sufficiently large dyadic interval. The source comparisons in the reviews give the other analytic inputs and the limits of the search.

**Joint limit sets.** In a [1 December deposit, Theorem 1](https://zenodo.org/records/24706104/files/ext_erdosproblems_5_limit_point_set_sc_ext2.pdf#page=1), Yi Yu finds one set of indices that occupies a positive fraction of every sufficiently large dyadic interval. Along those indices, every fixed nonempty window of consecutive prime gaps about the index, normalized by $`\log n`$, has a compact set of subsequential limits of positive Lebesgue measure in the corresponding dimension. Positive measure of the set of limits is a different conclusion from positive frequency of visits to specified neighbourhoods or positivity of a limiting density.
