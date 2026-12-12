# Alexandersson’s border-strip question

**Partial theorem.** For all sufficiently large $n$, for every input $\lambda$ and Schur index $\nu$ of size $n$ satisfying any of the conditions below,

```math
[s_\nu]\sum_{\mu\vdash n} |\mathrm{BST}(\lambda,\mu)|p_\mu
\ \ge\ f^\lambda f^\nu/250 .
```

* The index $\nu$ has at most $2n/3$ rows.
* Both the longest row and the longest column of $\lambda$ have length at most $n/2$. This covers every index for those inputs.
* One row or column of $\lambda$ has length at least $(1-\delta_0)n$, for some absolute $\delta_0>0$. Again this covers every index.

Here $f$ counts standard Young tableaux. At most $n p(\lfloor n/3\rfloor)$ indices could still fail at a large size, an exponentially small fraction in $\sqrt n$. The remaining asymptotic case has a tall index and an input with a majority row or column bounded away from full size. The starting degree and the constant $\delta_0$ are ineffective. This is an unranked partial result. It does not resolve [issue 176](https://github.com/1337isnot1337/solved-conjectures/issues/176).

The [proof](PROOF.md) bounds the limiting character sum, then treats indices with one long row separately. The [estimates](ESTIMATES.md) explain how to control the unsigned count by averaging characters on commutators and how to handle the case when both diagrams have a long row, possibly after transposing the input. The [extension to every index for the second family](TALL.md) combines the character estimates with exact polynomial inequalities at size 22. The [third range](EDGE.md) follows from a uniform asymptotic formula as the input approaches a row or column and the index approaches a column. In that joint limit the ratio to $`f^\lambda f^\nu`$ tends to infinity, even when the number of boxes outside each long line tends to infinity.

## Source and conventions

Per Alexandersson's [20 February 2020 question](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux) and [research list](https://www.symmetricfunctions.com/various-research.htm) ask for Schur positivity for every partition. Follow the author's [tableau definition](https://www.symmetricfunctions.com/borderStripTableaux.htm). Labels weakly increase along rows and columns, and a label forms a connected skew shape with no square of four cells. Add the largest parts first. Each partition weight occurs once with no centralizer denominator. Count every filling before cancellation. For example, at shape and weight $(2,1)$ there are two fillings and the character value is zero.

When the input is one row the sum is the Frobenius characteristic of the conjugation action on the symmetric group, since the trace is the centralizer size. General weights depend on the order in which the strips are added. The proof uses this order to compare prefixes and to group equal lengths.

## Prior-resolution check, 12 December 2026

* [Left to Solve](https://lefttosolve.com/p/mo-353150) reports a checked statement. The [declaration](https://github.com/lefttosolve2/open-math-agents/blob/af3babfcff6d51be2c041704d2d8b65f0ed53389/proofs/mo-353150.lean), [review](https://github.com/lefttosolve2/open-math-agents/issues/190195) and [scope record](https://github.com/tharunekam/math-work/blob/7dfa3cc9f4bc47874bf93e9e542cbb84e2c8324c/research/lefttosolve/mo-353150/publication-review-20261204/mo-353150.json) concern degree three only.
* [Alexandersson, Pfannerer, Rubey and Uhlin, Corollary 27](https://arxiv.org/pdf/2004.01140#page=15) gives the equal-length sign fact used for each block. Their Theorem 28 compares uniform strip sizes. [Pfannerer's descent refinement](https://arxiv.org/abs/2105.13750) also concerns equal lengths. Here the product of restricted character ratios controls the mixed lengths in the original problem.
* [Sundaram's interval sums](https://doi.org/10.37236/8186) select sets of partitions. [Bounded-interval higher Lie positivity](https://arxiv.org/abs/2607.12749) uses a divisor sum. Neither result supplies the tableau multiplicities in this question. We use the classical Roichman and Vershik–Kerov estimates in their stated scopes.
* The [screening record](https://github.com/1337isnot1337/solved-conjectures/issues/176#issuecomment-7652478342) covers both catalogues, the prior-art venues, query terms, nearby results and access limits. The [November check](https://github.com/1337isnot1337/solved-conjectures/issues/176#issuecomment-7120871299) already tested all partitions through size 20. The prepublication repeat on `main` c568ea65d and `research` 1dc00f630 found only this campaign. The arXiv API returned four nearby papers on the repeat, including the two above. OpenAlex and Semantic Scholar remained throttled. We found no earlier resolution in this bounded search.

## Verification

The first and third ranges have written proofs. The second also uses an exact computer-assisted certificate. All have author checks. No independent mathematical review, external refereeing or Lean verification. From the directory containing [the diagnostic checker](check.py) and [the finite certificate](tall.py), run

```sh
python3 -I -O -B check.py
python3 -O -B tall.py
python3 -O -B edge.py
```

The homelab run verified the rational inequalities and checked the commutator and coefficient bounds on all 434 input and weight pairs through size seven. For the second moment the checker enumerates the block permutations directly and evaluates the resulting characters by signed rim-hook removal. The exact lower margin in the long-column calculation is $`682077765595/151238687564601>1/250`$. These diagnostic tests check the estimates. The separate certificate checks 23 coefficients for each of the 1,002 shapes of size 22 and bounds the infinite tail by rational arithmetic. A second author calculation by summing over whole weight partitions reproduced all 1,002 polynomials.

The [asymptotic formula checks](edge.py) compare the marked-subset identity with direct character evaluation in 14,244 cases. They also test the auxiliary count when the largest part exceeds twice the input defect in 6,058 cases and the main-term recurrence in 400 cases. These are finite checks of identities used in the proof.
