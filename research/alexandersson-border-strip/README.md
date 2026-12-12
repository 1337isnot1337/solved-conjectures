# Alexandersson’s border-strip question

**Partial theorem.** For all sufficiently large $n$, every input shape $\lambda$ and every Schur index $\nu$ of size $n$ with at most $2n/3$ rows,

```math
[s_\nu]\sum_{\mu\vdash n} |\mathrm{BST}(\lambda,\mu)|p_\mu
\ \ge\ f^\lambda f^\nu/250 .
```

Here $f$ counts standard Young tableaux. At most $n p(\lfloor n/3\rfloor)$ indices could still fail at a large size, an exponentially small fraction in $\sqrt n$. Tall indices and the unbounded gap between any finite check and the asymptotic result remain open. This is an unranked partial result. It does not resolve [issue 176](https://github.com/1337isnot1337/solved-conjectures/issues/176).

The [proof](PROOF.md) bounds the limiting character sum, then treats indices with one long row separately. The [estimates](ESTIMATES.md) explain how to control the unsigned count by averaging characters on commutators and how to handle the case when both diagrams have a long row, possibly after transposing the input.

## Source and conventions

Per Alexandersson's [20 February 2020 question](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux) and [research list](https://www.symmetricfunctions.com/various-research.htm) ask for Schur positivity for every partition. Follow the author's [tableau definition](https://www.symmetricfunctions.com/borderStripTableaux.htm). Labels weakly increase along rows and columns, and a label forms a connected skew shape with no square of four cells. Add the largest parts first. Each partition weight occurs once with no centralizer denominator. Count every filling before cancellation. For example, at shape and weight $(2,1)$ there are two fillings and the character value is zero.

When the input is one row the sum is the Frobenius characteristic of the conjugation action on the symmetric group, since the trace is the centralizer size. General weights depend on the order in which the strips are added. The proof uses this order to compare prefixes and to group equal lengths.

## Prior-resolution check, 12 December 2026

* [Left to Solve](https://lefttosolve.com/p/mo-353150) reports a checked statement. The [declaration](https://github.com/lefttosolve2/open-math-agents/blob/af3babfcff6d51be2c041704d2d8b65f0ed53389/proofs/mo-353150.lean), [review](https://github.com/lefttosolve2/open-math-agents/issues/190195) and [scope record](https://github.com/tharunekam/math-work/blob/7dfa3cc9f4bc47874bf93e9e542cbb84e2c8324c/research/lefttosolve/mo-353150/publication-review-20261204/mo-353150.json) concern degree three only.
* [Sundaram's interval sums](https://doi.org/10.37236/8186) select sets of partitions. [Bounded-interval higher Lie positivity](https://arxiv.org/abs/2607.12749) uses a divisor sum. Neither result supplies the tableau multiplicities in this question. We use the classical Roichman and Vershik–Kerov estimates in their stated scopes.
* The [screening record](https://github.com/1337isnot1337/solved-conjectures/issues/176#issuecomment-7652478342) covers both catalogues, the prior-art venues, query terms, nearby results and access limits. The [November check](https://github.com/1337isnot1337/solved-conjectures/issues/176#issuecomment-7120871299) already tested all partitions through size 20. We found no earlier resolution in this bounded search.

## Verification

Written proof with author checks. No independent mathematical review, external refereeing or Lean verification. From the directory containing [the checker](check.py), run

```sh
python3 -I -O -B check.py
```

The homelab run verified the rational inequalities and checked the commutator and coefficient bounds on all 434 input and weight pairs through size seven. For the second moment the checker enumerates the block permutations directly and evaluates the resulting characters by signed rim-hook removal. The exact lower margin in the long-column calculation is $`682077765595/151238687564601>1/250`$. The finite tests check the estimates, while the asymptotic conclusion uses the written proof.
