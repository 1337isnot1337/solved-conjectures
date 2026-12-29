# Endpoint theorem, sources and checks

[Proof](endpoint.md) · [Signed resolvent inequality](resolvent.md) · [Finite diagnostic](check_entropy.py)

## Scope and earlier work

The target is [K. M. R. Audenaert, Conjecture 1, equations (1)–(2)](https://arxiv.org/pdf/math/0702186v2#page=2),
published in [Linear Algebra and its Applications 428 (2008)](https://doi.org/10.1016/j.laa.2007.08.007).
The [research screen of 12 December 2026](https://github.com/1337isnot1337/solved-conjectures/issues/213#issuecomment-7651959635)
updates the [source audit](https://github.com/1337isnot1337/solved-conjectures/blob/7c46a2995b5ab892ef613a99086b7c7a3b314db7/research/audenaert-norm-compression/SOURCE_AUDIT.md).
Audenaert’s conjecture asks for **every** table and **every** exponent
in the stated ranges. The present result supplies a right neighborhood
of one for each fixed table. This local result alone cannot exclude a sequence
of violations in which both the exponent and the matrix vary.

The known trace comparison is used as input. The
[November trace-norm note, equation (2)](https://github.com/mxym/math/blob/4a51ff772a566451627b9ff41f6248518561d9d4/research/two-row-trace-norm-compression/README.md)
gives a deficit identity using the Gram matrix of block trace norms.
[Ma Yicen, Theorem 1](https://doi.org/10.5281/zenodo.24771247)
characterizes equality by the square of this matrix. Here we deduce
simultaneous block alignments from trace equality. The signed
resolvent estimate then gives a strict first variation outside
the all-exponent equality forms.

Ma's [interval paper](https://doi.org/10.5281/zenodo.24859135) reports
a uniform comparison for $`398/299\le p\le3/2`$ and its dual.
[Local stability](https://doi.org/10.5281/zenodo.24860975) concerns
perturbing a tensor at fixed interior exponent. We instead hold the
matrix fixed and perturb the exponent at the trace endpoint. The
[earlier entropy question](https://github.com/1337isnot1337/solved-conjectures/blob/7c46a2995b5ab892ef613a99086b7c7a3b314db7/research/audenaert-norm-compression/ENTROPY_DERIVATIVE.md)
is at two. In that note’s notation, [Vuong’s Theorem 1.1](https://zenodo.org/records/25179211/files/Schatten%20norm%20compression.pdf#page=1)
gives $`F(p)\ge0`$ to the left of two and $`F(p)\le0`$ to the right.
Since $`F(2)=0`$, either side implies $`F'(2)\le0`$, precisely the
non-strict entropy inequality (2). This deduction from the reported
theorem gives no strictness or equality criterion at the trace endpoint. No earlier proof of the precise endpoint
variation was located in the bounded screen, including a refresh for
trace equality, entropy, exponent derivatives and near-one estimates.

## Proof checks

- Trace equality provides equality in **each** Schur complement
  since the deficits are nonnegative. For a positive-product column
  the temporary row choice may depend on the column. A negative-product
  column fixes the mixed term in all the right Grams, removing this
  dependence. If no product is positive, there is no such step to do.
- The sign count is over a complex Hilbert space. Its internal
  dimension is $`d^2`$. Equating two off-diagonal blocks is a complex
  linear restriction. In particular it does not take an adjoint.
  The last weighted mean saves one full internal dimension in the
  count of negative directions.
- Zero cells of the scalar trace table give identically zero
  blocks on the segment. They are omitted before taking derivatives.
  The positive definite approximants restore the signed resolvent
  inequality and leave the omitted terms zero in the chosen direction.
- If the integrated Hessian gap vanishes at the scalar endpoint of
  the segment, it vanishes for all parameters in the integral by
  continuity. Two distinct eigenvalues force commutation. The remaining
  scalar rank-one kernel test or a zero cell forces tensor structure.

## Finite check

Run `python3 check_entropy.py` with SymPy 1.14.0. The script forms
the full operator difference in (1) of the [resolvent proof](resolvent.md)
using row-major vectorization. It checks positivity by exact symmetric
elimination, including the rule that a zero pivot must have a zero
remaining column. It also checks the frame, matrix, off-diagonal
and cell hypotheses. For parameters $`0,1/3,1/2,1`$ in that order
the ranks obtained were

| Internal size | Columns | Ranks of the positive difference |
| ---: | ---: | :--- |
| 1 | 2 | 2, 2, 2, 2 |
| 2 | 2 | 8, 8, 8, 8 |
| 1 | 4 | 3, 3, 3, 2 |
| 2 | 4 | 12, 12, 12, 8 |

The size-two blocks are noncommuting. The proof does not require these
computations. Author self-check only, without independent mathematical
review, external refereeing or Lean verification.
