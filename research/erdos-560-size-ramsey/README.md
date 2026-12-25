# Erdős 560 and the diagonal size Ramsey number

The strongest result here is an upper bound for the unrestricted problem. For some absolute $`c>0`$ and all sufficiently large $`n`$, we obtain

```math
\widehat r(K_{n,n})\le \frac e2 n^3 2^n\left(1-c\sqrt{\frac{\log n}{n}}\right).
```

The proof at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/MOMENTS.md uses interpolation and high moments to control overlaps between samples of rows. An independent, shorter argument at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/UPPER.md gives a relative saving of $`a/\sqrt n`$ for any fixed $`a<3+2\sqrt2`$. The result improves the second term of the classical construction. It does not determine the order of growth.

In the other direction, https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/LOWER.md gives the lower bound $`(e^{-2}-o(1))n^2 2^n`$ and proves a stability result. A Ramsey host approaching this bound would need almost all its edges in a subgraph with only an $`o(1/n)`$ fraction of its pairs missing. If the host has clique number $`o(n)`$, the lower bound doubles.

The weighted counting argument at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/STARS.md locates the limit of a single fixed average of star counts. The argument below concerns a separate obstacle for constructions in the other direction.

## Binary rank of avoiding colorings

For every fixed pair of positive constants $`\alpha,\beta`$, there is a constant $`\delta>0`$ with the following property for all sufficiently large $`n`$. Suppose a red–blue matrix has at least $`\alpha n^2`$ rows and at least $`\beta n 2^n`$ columns. If it has no constant $`n`$ by $`n`$ submatrix, then

```math
\mathop{\mathrm{rank}}_{\mathbb{F}_2} M > (1+\delta)n.
```

Here the two colors are encoded by zero and one. The columns may repeat. In particular, using an arbitrary multiset of binary seeds of length $`n+o(n)`$ and an affine test per row cannot give an avoiding coloring at this scale. The matrix of an affine construction has rank at most the seed length plus one.

## Relation to Erdős 560

The question at https://www.erdosproblems.com/560 asks for the size Ramsey number of the complete bipartite graph with both parts of size $`n`$. Conlon, Fox and Wigderson conjecture order $`n^3 2^n`$ in Conjecture 5.1 of https://arxiv.org/abs/2111.05420. Their Proposition 2.1 uses a complete bipartite host with parts of orders $`n^2`$ and $`n2^n`$. A proof of the conjectured lower bound would need avoiding colorings even on these hosts when the product of the two constants is sufficiently small.

A count of distinct column vectors alone gives only the lower bound $`\log_2(\beta n2^n/(n-1))`$ on rank, since every vector can occur at most $`n-1`$ times. We obtain a linear excess by repeatedly choosing a block of rows subject to one parity constraint. The constraint raises the fraction of surviving columns. We must also keep almost all of the chosen rows linearly independent so that this operation can be repeated in smaller quotients.

This is a restriction on possible colorings. It leaves the unrestricted size Ramsey problem open.

## A parity estimate

Let $`u_1,\ldots,u_m`$ be a list of vectors in a binary vector space of dimension $`r`$. For even $`p\ge4`$, take $`p`$ independent uniform indices, then condition on the sum of the chosen vectors being zero. Write $`\mu_i`$ for the conditional probability of index $`i`$ in the first position. For any linear functional $`v`$, write $`\sigma_i=(-1)^{v(u_i)}`$. Then

```math
\mu_i\le \frac{2^{r/p}}{m},
\qquad
\Pr(\text{all chosen signs positive}\mid \text{sum zero})
\ge 2^{-p}\left(2+2p\sum_i\mu_i\sigma_i\right).
```

Indeed, on the dual space put $`f(x)=m^{-1}\sum_i(-1)^{x(u_i)}`$ and $`M_p=\mathbb E_x f(x)^p`$. Character orthogonality gives the conditioning probability $`M_p\ge 2^{-r}`$, using the term at zero. Also

```math
m M_p\mu_i=\mathbb E_x (-1)^{x(u_i)}f(x)^{p-1}
\le M_p^{1-1/p}
```

by Hölder. The probability of positive signs and zero sum before conditioning equals $`2^{-p}\mathbb E_x(f(x)+f(x+v))^p`$. For real $`a,b`$,

```math
(a+b)^p\ge a^p+b^p+p(a^{p-1}b+ab^{p-1}).
```

For like signs expand. For opposite signs take $`|a|\ge |b|`$, scale to $`|a|=1`$ and use $`(1-|b|)^p\ge 1-p|b|`$ and $`|b|^p-p|b|^{p-1}\le0`$. Averaging the inequality gives the asserted bound since both mixed expectations equal $`M_p\sum_i\mu_i\sigma_i`$.

We also need a bound for repeated indices. Under the zero-sum condition the probability that two specified positions agree is $`M_{p-2}/(mM_p)\le 2^{2r/p}/m`$, by cancellation of equal vectors and Hölder. Under the additional condition of all positive signs, the same bound holds with $`m`$ replaced by the number of positive indices. Indeed, imposing the sign restriction first gives independent uniform draws from that shorter list.

## Retaining columns

Write $`A`$ for the row count. Flip both colors throughout if necessary and retain a set of at least half the columns, each with at least $`A/2`$ zeros. The flip costs at most one in rank. Represent rows as vectors in a binary space of dimension the new rank and columns as functionals on that space, using a rank factorization.

After choosing $`t`$ distinct rows retain all the initial columns zero on them. Let $`U`$ be this set of column indices, $`s=n-t`$ and $`W=|U|2^{-s}`$. As long as $`|U|\ge n`$, every row in the span of the chosen rows vanishes on $`U`$. Hence at most $`n-1`$ row indices lie in that span, or we already have a constant rectangle. Use all $`m`$ rows outside that span as candidates, so $`m\ge A-n`$. Each surviving column has mean sign on the candidates at least $`-2n/m`$. All surviving functionals descend to the quotient by the chosen span.

A greedy choice of one row of largest mean sign across $`U`$ therefore multiplies $`W`$ by at least $`1-2n/m`$ and increases the chosen rank by one. Over at most $`n`$ such steps the product of these lower bounds is at least $`\exp(-8/\alpha)`$ for large $`n`$.

Put $`\epsilon=1/2048`$, $`\eta=10^{-5}\min(1,\alpha,\sqrt{\alpha})`$ and $`c_0=(\beta/2)\exp(-8/\alpha)`$. Start with greedy choices until $`s=\lfloor\eta n\rfloor`$. Throughout this stage $`W\ge c_0 n`$ and $`|U|\ge n`$ for large $`n`$, by induction.

## One block

Fix any constant $`0<\lambda<\eta/2`$. Suppose $`\lambda n\le s\le\eta n`$, $`W\ge c_0 n`$ and the quotient dimension $`r`$ is at most $`2s`$. Let $`p`$ be the largest even integer at most $`s/2`$, so $`p\ge s/3`$ for large $`n`$.

If some candidate has mean sign across $`U`$ at least $`\epsilon/p`$, choose it. This multiplies $`W`$ by at least $`1+\epsilon/p`$. Otherwise let $`b_i`$ be the respective mean signs. The average of $`b_i`$ is at least $`-2n/m`$ and all are below $`\epsilon/p`$. Thus the average of their negative parts is at most $`\epsilon/p+2n/m`$. Apply the parity estimate to the candidate rows in the quotient. Since $`r/p\le 6`$, it gives

```math
\sum_i\mu_i b_i\ge -64(\epsilon/p+2n/m).
```

Consequently the expected number of surviving columns after a conditioned block is at least $`1.8\,|U|2^{-p}`$. Indeed $`128(\epsilon+2pn/m)<0.2`$ by the choice of $`\eta`$. For each column, conditional on its survival and on zero sum, the chance of any repeat is at most

```math
\binom p2 \frac{2^{12}}{A/2-n}<0.01.
```

Discarding blocks with repeats therefore costs at most one percent of this expectation.

We can also discard blocks with fewer than $`n`$ survivors at cost at most $`n=o(|U|2^{-p})`$. In every remaining block each prefix has at least $`n`$ survivors, so fewer than $`n`$ indices lie in the span reached so far. Put $`h=\lceil n/\sqrt{\log n}\rceil`$. Before conditioning, the probability of at least $`h`$ dependent choices while keeping at least $`n`$ survivors is at most $`2^p(n/m)^h`$. To see this, specify the dependent positions and expose the independent random draws in order, stopping if the survivor count falls below $`n`$. Conditioning costs a factor at most $`2^r`$. Since $`r\le 2n`$ and $`m\ge\alpha n^2-n`$, the resulting bound is $`o(2^{-p})`$. Even charging $`|U|`$ for each discarded block gives a negligible loss.

There is therefore a block of $`p`$ distinct new rows raising the rank by at least $`p-h`$ and multiplying $`W`$ by at least $`3/2`$.

## Iteration

Write $`\gamma=\epsilon/2`$. In either case, if the new remaining count is $`s'`$, then $`W`$ increases by a factor at least $`(s/s')^\gamma`$. For one row use $`(1+1/(s-1))^\gamma\le 1+\gamma/(s-1)`$. For a block use $`s'\ge s/2`$.

Choose $`\lambda`$ so small that $`c_0(\eta/(2\lambda))^\gamma>2\exp(8/\alpha)`$ and take $`\delta=\lambda/4`$. Suppose the original rank were at most $`(1+\delta)n`$. Iterate until $`s<\lambda n`$. Each block removes at least one third of the remaining rows needed, so the number of blocks is bounded in terms of $`\eta,\lambda`$ alone. The single-row choices are independent modulo the current span. Thus the cumulative rank loss is $`O_{\eta,\lambda}(h)=o(n)`$. At every step with $`s\ge\lambda n`$ the quotient dimension is at most $`s+\delta n+1+o(n)\le 2s`$, as required. The lower bound on $`W`$ ensures enough surviving columns for each application.

At the stopping point telescoping gives $`W>2n\exp(8/\alpha)`$. Complete the selection greedily. The final $`W`$ is the number of common zero columns and exceeds $`n`$, a contradiction.

## Status and sources

OpenAI Codex developed this argument for Cinna Davis on 25 December 2026. It is a written research note without Lean verification. A second Codex agent read the argument independently, checking the parity estimate, the losses from discarding tuples and the rank bookkeeping. This was an internal review. The target and checks are tracked at https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8076641280. The finite algorithm in https://github.com/lefttosolve2/open-math-agents/pull/260815 does not estimate asymptotic growth. The result for three vertices per side at https://doi.org/10.5281/zenodo.25607010 concerns a different regime.

If you use the argument, please cite this note at https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-560-size-ramsey and https://itsdavis.com/.
