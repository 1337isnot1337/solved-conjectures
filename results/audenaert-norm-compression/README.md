# Audenaert’s two-row norm-compression conjecture

**Partial result.** Written proofs and exact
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
[Trung Dung Vuong’s 14 December manuscript, Theorem 1.1](https://zenodo.org/records/25179211/files/Schatten%20norm%20compression.pdf#page=1), reports both comparisons in [Audenaert’s Conjecture 1](https://arxiv.org/pdf/math/0702186v2#page=2) for arbitrary compatible complex blocks. This includes the lower inequality for $`3/2<p<2`$ and the reverse inequality for $`2<p<3`$, the ranges left open in the 12 December audit. The proof here remains partial. This update compares statements only.

## The uniform bound

The [proof](interval.md) uses [Ma's two-column reduction](columns.md).
When the scalar gradient has a negative entry, we leave that block
free in a dual matrix and charge a penalty for its norm. The
[completion theorem](completion.md) gives joint concavity of the
minimum for **every** $`q\ge2`$. It controls simultaneous variations
on the two sides of a matrix by [interpolation](kernels.md) for
$`q\ge4`$ and a [double boundary integral](mixed.md) and
[pointwise bound](majorant.md) below four.

## Signed comparisons through two

For two block columns the [signed theorem](signed.md) proves the
lower comparison for every $`1<p<2`$ whenever the gradient of
$`\|C_p(T)\|_p^p/p`$ in the scalar table has a negative entry.
For two columns the full lower and upper inequalities at
conjugate exponents are equivalent.

For any number of columns the [max-min theorem](opposite.md)
gives the lower comparison when at most one column of the
gradient has both entries strictly positive. The
[Stieltjes formula](stieltjes.md) gives a shorter proof of
the interpolation inequalities and controls the subtraction
of a norm power at the maximizing block.

## Trace equality

The [first variation theorem](endpoint.md) identifies the cases of
zero derivative at trace-norm equality. They have equality at every
exponent. All other trace equalities have strictly positive derivative
of the power gap. The proof uses a
[signed resolvent inequality](resolvent.md).

## Verification

- [Interval audit](interval-audit.md) and [exact interpolation checks](check_completion.py)
- [Mixed-kernel and double boundary checks](check_mixed.py)
- [Stieltjes density checks](check_stieltjes.py)
- [Endpoint audit](audit.md) and [exact resolvent checks](check_entropy.py)
- [Tracking issue and remaining exponents](https://github.com/1337isnot1337/solved-conjectures/issues/213)

Use Python 3.12 with SymPy 1.14.0 for the fourth command.

```bash
python3 check_completion.py
python3 check_mixed.py
python3 check_stieltjes.py
python3 check_entropy.py
```
