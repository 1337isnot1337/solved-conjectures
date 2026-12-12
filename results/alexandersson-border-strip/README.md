# Alexandersson’s border-strip question

**Partial theorem.** For all sufficiently large $n$, for every input $\lambda$ and Schur index $\nu$ of size $n$ satisfying **either** of the conditions below,

```math
[s_\nu]\sum_{\mu\vdash n} |\mathrm{BST}(\lambda,\mu)|p_\mu
\ \ge\ f^\lambda f^\nu/250 .
```

* The index $\nu$ has at most $2n/3$ rows.
* Both the longest row and the longest column of $\lambda$ have length at most $n/2$. This covers every index for those inputs.

Here $f$ counts standard Young tableaux. At most $n p(\lfloor n/3\rfloor)$ indices could still fail at a large size, an exponentially small fraction in $\sqrt n$. The remaining asymptotic case has a tall index and an input with a majority row or column. The starting degree is ineffective. This is an unranked partial result. It does not resolve [issue 176](https://github.com/1337isnot1337/solved-conjectures/issues/176).

The [proof](PROOF.md) bounds the limiting character sum, then treats indices with one long row separately. The [estimates](ESTIMATES.md) explain how to control the unsigned count by averaging characters on commutators and how to handle the case when both diagrams have a long row, possibly after transposing the input. The [extension to every index for the second family](TALL.md) combines the character estimates with exact polynomial inequalities at size 22.

## Source and conventions

Per Alexandersson's [20 February 2020 question](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux) and [research list](https://www.symmetricfunctions.com/various-research.htm) ask for Schur positivity for every partition. Follow the author's [tableau definition](https://www.symmetricfunctions.com/borderStripTableaux.htm). Labels weakly increase along rows and columns, and a label forms a connected skew shape with no square of four cells. Add the largest parts first. Each partition weight occurs once with no centralizer denominator. Count every filling before cancellation. For example, at shape and weight $(2,1)$ there are two fillings and the character value is zero.

When the input is one row the sum is the Frobenius characteristic of the conjugation action on the symmetric group, since the trace is the centralizer size. General weights depend on the order in which the strips are added. The proof uses this order to compare prefixes and to group equal lengths.

## Prior-resolution check, 12 December 2026

* [Left to Solve](https://lefttosolve.com/p/mo-353150) reports a checked statement. The [declaration](https://github.com/lefttosolve2/open-math-agents/blob/af3babfcff6d51be2c041704d2d8b65f0ed53389/proofs/mo-353150.lean), [review](https://github.com/lefttosolve2/open-math-agents/issues/190195) and [scope record](https://github.com/tharunekam/math-work/blob/7dfa3cc9f4bc47874bf93e9e542cbb84e2c8324c/research/lefttosolve/mo-353150/publication-review-20261204/mo-353150.json) concern degree three only.
* [Alexandersson, Pfannerer, Rubey and Uhlin, Corollary 27](https://arxiv.org/pdf/2004.01140#page=15) gives the equal-length sign fact used for each block. Their Theorem 28 compares uniform strip sizes. [Pfannerer's descent refinement](https://arxiv.org/abs/2105.13750) also concerns equal lengths. Here the product of restricted character ratios controls the mixed lengths in the original problem.
* [Sundaram's interval sums](https://doi.org/10.37236/8186) select sets of partitions. [Bounded-interval higher Lie positivity](https://arxiv.org/abs/2607.12749) uses a divisor sum. Neither result supplies the tableau multiplicities in this question. We use the classical Roichman and Vershik–Kerov estimates in their stated scopes.
* The [screening record](https://github.com/1337isnot1337/solved-conjectures/issues/176#issuecomment-7652478342) covers both catalogues, the prior-art venues, query terms, nearby results and access limits. The [November check](https://github.com/1337isnot1337/solved-conjectures/issues/176#issuecomment-7120871299) already tested all partitions through size 20. The prepublication repeat on `main` c568ea65d and `research` 1dc00f630 found only this campaign. The arXiv API returned four nearby papers on the repeat, including the two above. OpenAlex and Semantic Scholar remained throttled. We found no earlier resolution in this bounded search.

## Verification

The first range has a written proof. The second also uses an exact computer-assisted certificate. This AI-assisted contribution to Cinna Davis’s collection has author checks, no independent mathematical review, no external refereeing and no Lean formalization. See the [research history](https://github.com/1337isnot1337/solved-conjectures/tree/d4918a7c11a89d1b3efa76314b1a6cc3f993574c/research/alexandersson-border-strip). From the directory containing [the diagnostic checker](check.py) and [the finite certificate](tall.py), run

```sh
python3 -I -O -B check.py
python3 -O -B tall.py
```

The homelab run verified the rational inequalities and checked the commutator and coefficient bounds on all 434 input and weight pairs through size seven. For the second moment the checker enumerates the block permutations directly and evaluates the resulting characters by signed rim-hook removal. The exact lower margin in the long-column calculation is $`682077765595/151238687564601>1/250`$. These diagnostic tests check the estimates. The separate certificate checks 23 coefficients for each of the 1,002 shapes of size 22 and bounds the infinite tail by rational arithmetic. A second author calculation by summing over whole weight partitions reproduced all 1,002 polynomials.
