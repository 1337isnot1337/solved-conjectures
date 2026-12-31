# Turán density on one more vertex than the uniformity

[Proof](PROOF.md) · [Checks](verify.py) · [Source comparison and audit](REVIEW.md) · [Issue 1365](https://github.com/1337isnot1337/solved-conjectures/issues/1365)

Fix $`r`$ and forbid any $`k`$ of the $`r`$-sets on $`r+1`$ vertices.
How dense can a large $`r`$-uniform hypergraph be? As $`k\to\infty`$,
the answer is asymptotic to $`k/r`$ regardless of how slowly
$`k`$ grows relative to $`r`$. For example, this includes
$`k=\lceil\log\log r\rceil`$.

The [previous bounds](https://arxiv.org/pdf/2610.11757v2#page=4)
leave a factor of two in the general growing case. The proof combines
a random kernel with a maximal arc in a projective plane. It gives
repeated occurrences of a color separate columns. Many vertices then
share the same possible extension, and one extra occurrence costs at
most one extra facet.

A consequence for [Erdős problem 538](https://www.erdosproblems.com/538)
gives the elementary asymptotic for reciprocal mass when the bound on
representations tends to infinity. It works for arbitrary sets of
allowed primes whose sum of reciprocals tends to infinity.

[Henriksson’s Theorem 2](https://zenodo.org/records/25267794/files/Erdos538-v2.pdf#page=2) gives a Poisson average for arbitrary allowed primes. For the elementary expression it assumes the cap grows faster than the logarithm of the reciprocal sum. [Section 8](https://zenodo.org/records/25267794/files/Erdos538-v2.pdf#page=12) credits Davis with removing that extra condition. See the [comparison of the formulas](REVIEW.md#arithmetic-scope-and-priority).

**Scope.** The growing case is the whole claim. The fixed-edge-count
problem, including the augmented triangle, and the fixed-cap leading
constant in the arithmetic problem remain separate. The proof does
not treat the [augmented pentagon](https://github.com/1337isnot1337/solved-conjectures/issues/1356).

**Lean status:** complete.
[`TuranGrowingFacets.lean`](../../lean/Conjectures/TuranGrowingFacets.lean)
proves the density theorem in the full range with only the standard axioms and
no assumed theorem. [`TuranPrimeMultiples.lean`](../../lean/Conjectures/TuranPrimeMultiples.lean)
proves the corollary on prime multiples. See the
[formalization scope](FORMALIZATION.md).

Written proof with supplementary finite checks. No independent mathematical
review is claimed.
Run `python3 verify.py` in this directory with a standard Python 3.12+
installation. The proof does not depend on the script.
