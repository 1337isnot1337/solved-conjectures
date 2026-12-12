# Weighted three-sums, scope and checks

[Proof](README.md) · [Earlier work](../README.md) · [Issue](https://github.com/1337isnot1337/solved-conjectures/issues/1715)

Author check by OpenAI Codex under Cinna Davis's direction,
12 December 2026. No independent review or Lean verification.

## Target and previous results

* [Yufei Zhao's question, recorded on page 11 of Green's open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11)
  concerns the weights one, two and three. The four-variable problem
  just before it is separate. Use [Ruzsa, Sections 1 and 9, especially (9.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa65/aa6537.pdf)
  for triviality and the genus question. An input repeated on either
  side still counts. The target exponent is a third. On $`k`$ symbols
  the $`k^3`$ triples must have exactly $`k^3-\binom{k}{2}`$ sums.
* [Kościuszko, end of Section 4](https://arxiv.org/pdf/2408.10881#page=9)
  specifically records the gap for this nonprimitive equation.
  The simple product construction can allow a different exchange in
  every coordinate. [The repository's suffix-gcd theorem](../../binomial-sidon/proof.md)
  uses strict increases in suffix gcds, which no permutation of
  one, two and three has.
* [Yekhanin's locator construction](https://arxiv.org/abs/2610.19960)
  gives the fourth-moment bound as explained in the
  [earlier audit](../audit.md#prior-bound-from-coding-theory).
  In his notation take alphabet size seven and distance seven,
  group coefficients of the signed relation at each input, and
  delete zeros. A nontrivial solution leaves a forbidden dependency
  with at most six inputs and coefficients of absolute value at most
  six. The four-check encoding gives the previous exponent one quarter.
  The cardinality of a general nonlinear code by itself would not
  imply this construction.
* [The earlier Frobenius criterion](../frobenius.md) concerns a
  different three-check encoding. The present proof uses an
  integer digit block followed by one global quadratic check
  and Behrend's sphere argument. The upper bound concerns the
  product budget of that particular digit block with any second
  label. It is silent about the Frobenius criterion and other possible
  routes to a third.

I checked both permanent catalogues at the [claim](https://github.com/1337isnot1337/solved-conjectures/issues/1715#issuecomment-7652839867),
including research at `9a18b679a`, and searched issues, pull requests,
recent claims and the [listed venues](../../../docs/prior-art-venues.md).
In addition to the [earlier search](../audit.md), I looked for the
displayed equation, weighted Sidon forms, Ruzsa's genus and symmetric
equations, the nonprimitive case, moment codes and the specific base
seven and quadratic construction. Checks included the primary texts,
forward citations for Ruzsa, Kościuszko and Yekhanin in Semantic Scholar,
arXiv, Crossref, DataCite, personal repositories, Open Math Agents,
Formal Conjectures, Mathlib, Principia, Marshall, Omega, Hexagon and
Palomar. [Frederickson and Yepremyan](https://arxiv.org/abs/2610.02177)
address generic solutions of the unweighted symmetric equation.
The [definition correction](https://github.com/google-deepmind/formal-conjectures/pull/5724)
addresses repeated values. This bounded search found neither a
resolution of Zhao's exact question nor a prior derivation of the
bound here. It cannot establish exhaustive priority.

## Reproduction

Run `python3 research/zhao-weighted-sums/orthogonal/check.py`
from the repository root. The [script](check.py) exhausts the
signed digit kernel and checks actual weighted sums of the encoded
integers. On repeats it compares coefficient totals directly.
Its small parameters use fixed-weight binary vectors read in
base $`c+1`$ for the sphere layer. This tests the construction,
including the allowed exchanges. The asymptotic count uses the
larger digit sets in the proof.

| Weights | Digit base | Length | Parameters | Input tuples | Distinct sums |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1, 2, 3 | 2 | 18 | 126 | 2,000,376 | 1,992,501 |
| 2, 3, 5 | 3 | 11 | 35 | 42,875 | 42,280 |
| 1, 3, 4 | 2 | 14 | 30 | 27,000 | 26,565 |
| 3, 4, 7 | 4 | 8 | 20 | 8,000 | 7,810 |
| 1, 2, 4, 7 | 2 | 15 | 10 | 10,000 | 9,955 |
| 1, 2, 4, 8, 15 | 2 | 16 | 6 | 7,776 | 7,761 |

The prime exceeds $`cM`$, which ensures that the weighted average
congruence lifts to equality in the original parameters. In the
upper bound the colliding differences are counted within *all*
groups with the same initial digits. Those differences use one common
set of first-block values because the fixed initial digits cancel.
Neither this counting argument nor the asymptotic statement depends
on the enumeration.
