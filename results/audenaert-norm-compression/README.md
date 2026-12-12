# Audenaert’s two-row norm-compression conjecture

**Partial result on an open problem.** Written proofs and exact
finite checks. No Lean formalization, independent mathematical
review or external refereeing.

For a finite complex matrix $T$ partitioned into two block rows
and any finite number of compatible block columns, let
$`C_p(T)=(\|T_{ij}\|_p)`$ be its table of Schatten norms.
We prove
```math
 \|T\|_p\ge\|C_p(T)\|_p\qquad(1\le p\le4/3).
```
There is no restriction on block ranks, dimensions or singular values.
The new interval relative to the
[previous results](interval-audit.md) is $`1<p<398/299`$.
The general question in
[Audenaert, Conjecture 1](https://arxiv.org/pdf/math/0702186v2#page=2)
remains open for $`3/2<p<2`$ and the reverse inequality for
$`2<p<3`$.

## The uniform bound

The [proof](interval.md) uses [Ma's two-column reduction](columns.md).
When the scalar gradient has a negative entry, we leave that block
free in a dual matrix and charge a penalty for its norm. The
[completion theorem](completion.md) gives joint concavity of the
minimum at dual exponents at least four. The proof uses a
[positive kernel comparison](kernels.md) to control simultaneous
variations on the two sides of a matrix.

## Trace equality

The [first variation theorem](endpoint.md) identifies the cases of
zero derivative at trace-norm equality. They have equality at every
exponent. All other trace equalities have strictly positive derivative
of the power gap. The proof uses a
[signed resolvent inequality](resolvent.md).

## Verification

- [Interval audit](interval-audit.md) and [exact interpolation checks](check_completion.py)
- [Endpoint audit](audit.md) and [exact resolvent checks](check_entropy.py)
- [Tracking issue and remaining exponents](https://github.com/1337isnot1337/solved-conjectures/issues/213)

Use Python 3.12 with SymPy 1.14.0 for the second command.

```bash
python3 check_completion.py
python3 check_entropy.py
```
