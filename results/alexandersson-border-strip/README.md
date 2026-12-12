# Alexandersson’s border-strip question

**Partial result for all sufficiently large degrees.** For every sufficiently large $n$ and every pair $\lambda,\nu$ of partitions of $n$,

```math
[s_\nu]\sum_{\mu\vdash n} |\mathrm{BST}(\lambda,\mu)|p_\mu
\ \ge\ f^\lambda f^\nu/250 ,
```

where $f$ counts standard Young tableaux. In particular, all these Schur coefficients are strictly positive. The threshold is ineffective. The original question includes every degree, and the earlier check through size 20 does not bridge the gap. [Issue 176](https://github.com/1337isnot1337/solved-conjectures/issues/176) remains open. This is an unranked, computer-assisted partial result.

## Proof guide

Start with [the theorem and reduction](MAJORITY.md). A hypothetical sequence of violations has limiting row and column proportions after passing to a subsequence.

* The [first range](PROOF.md) covers arbitrary inputs at Schur indices with at most $2n/3$ rows. The [estimates](ESTIMATES.md) control unsigned strip counts by averaging characters of commutators.
* The [size-22 calculation](TALL.md) handles every index if the longest input row and column each have length at most $7n/10$. A polynomial certificate and an infinite tail bound are both needed here.
* The [endpoint asymptotic](EDGE.md) treats inputs approaching one row or column. When the index also approaches one column, the ratio of the coefficient to $`f^\lambda f^\nu`$ tends to infinity. The proof sums unmarked parts by the generating function for self-conjugate partitions before taking absolute values.
* The [remaining range](MAJORITY.md#the-bead-estimate) uses a distinguished bead in the strip history. Removing it gives an explicit upper model. The model is exact when the largest part exceeds the residual degree. This makes the difference summable and reduces the required bounds to [a compact calculation](MAJORITY.md#the-compact-calculation) and a separate estimate near the endpoint.

## Source and conventions

Per Alexandersson's [20 February 2020 question](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux) and [research list](https://www.symmetricfunctions.com/various-research.htm) ask for Schur positivity for every partition. Follow the author's [tableau definition](https://www.symmetricfunctions.com/borderStripTableaux.htm). Labels weakly increase along rows and columns, and a label forms a connected skew shape with no square of four cells. Add the largest parts first. Each partition weight occurs once with no centralizer denominator. Count every filling before cancellation. For example, at shape and weight $(2,1)$ there are two fillings and the character value is zero.

When the input is one row the sum is the Frobenius characteristic of the conjugation action on the symmetric group, since the trace is the centralizer size. General weights depend on the order in which the strips are added. The proof uses this order to compare prefixes and to group equal lengths.

## Prior-resolution check, 12 December 2026

* [Left to Solve](https://lefttosolve.com/p/mo-353150) reports a checked statement. The [declaration](https://github.com/lefttosolve2/open-math-agents/blob/af3babfcff6d51be2c041704d2d8b65f0ed53389/proofs/mo-353150.lean), [review](https://github.com/lefttosolve2/open-math-agents/issues/190195) and [scope record](https://github.com/tharunekam/math-work/blob/7dfa3cc9f4bc47874bf93e9e542cbb84e2c8324c/research/lefttosolve/mo-353150/publication-review-20261204/mo-353150.json) concern degree three only.
* [Alexandersson, Pfannerer, Rubey and Uhlin, Corollary 27](https://arxiv.org/pdf/2004.01140#page=15) gives the equal-length sign fact used for each block. Their Theorem 28 compares uniform strip sizes. [Pfannerer's descent refinement](https://arxiv.org/abs/2105.13750) also concerns equal lengths. Here the product of restricted character ratios controls the mixed lengths in the original problem.
* [Sundaram's interval sums](https://doi.org/10.37236/8186) select sets of partitions. [Bounded-interval higher Lie positivity](https://arxiv.org/abs/2607.12749) uses a divisor sum. Neither result supplies the tableau multiplicities in this question. We use the classical Roichman and Vershik–Kerov estimates in their stated scopes.
* The [screening record](https://github.com/1337isnot1337/solved-conjectures/issues/176#issuecomment-7652478342) covers both catalogues, the prior-art venues, query terms, nearby results and access limits. The [November check](https://github.com/1337isnot1337/solved-conjectures/issues/176#issuecomment-7120871299) already tested all partitions through size 20. The prepublication repeat on `main` c568ea65d and `research` 1dc00f630 found only this campaign. The arXiv API returned four nearby papers on the repeat, including the two above. OpenAlex and Semantic Scholar remained throttled. We found no earlier resolution in this bounded search.

## Verification

This contribution to Cinna Davis’s collection has author checks, no independent mathematical review, no external refereeing and no Lean formalization. See the [research history](https://github.com/1337isnot1337/solved-conjectures/tree/60b371a4e1e9bff113cf0069a2afb682a510718f/research/alexandersson-border-strip). From the directory containing [the diagnostic checker](check.py), [the size-22 certificate](tall.py) and [the rectangle certificate](majority.py), run

```sh
python3 -I -O -B check.py
python3 -O -B tall.py
python3 -O -B edge.py
python3 -O -B majority.py
```

The homelab run verified the rational inequalities and checked the commutator and coefficient bounds on all 434 input and weight pairs through size seven. For the second moment the checker enumerates the block permutations directly and evaluates the resulting characters by signed rim-hook removal. The exact lower margin in the long-column calculation is $`682077765595/151238687564601>1/250`$. These diagnostic tests check the estimates. The separate certificate checks 23 coefficients for each of the 1,002 shapes of size 22 and bounds the infinite tail by rational arithmetic. A second author calculation by summing over whole weight partitions reproduced all 1,002 polynomials.

The [asymptotic formula checks](edge.py) compare the marked-subset identity with direct character evaluation in 14,244 cases. They also test the auxiliary count when the largest part exceeds twice the input defect in 6,058 cases and the main-term recurrence in 400 cases. These are finite checks of identities used in the proof.

The two certificates are part of the proof. The first also checks five intervals between 51 and 70 percent. The second uses rational bounds on 131 terminal rectangles at maximum depth 12, including those covered by the separate endpoint argument. No floating-point or probabilistic decision enters either certificate.
