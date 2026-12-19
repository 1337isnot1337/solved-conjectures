# Grinshpan’s coefficient conjecture and the Lyzzaik–Styer inequalities

**Written resolution of the polynomial-composition problem.** For every
integer $`P\ge1`$, every analytic univalent function $`f`$ on the unit disk
and every polynomial $`Q`$ of degree at most $`P`$, write
$`Q(f(z))=\sum_{n\ge0} b_n z^n`$. For every $`n>P`$ the sharp bound is

```math
 |b_n|\le\sum_{k=1}^P
 \frac{2k(n+P)!}{(P+k)!(P-k)!(n-P-1)!(n^2-k^2)}\,|b_k|.
```

The Koebe function $`z/(1-z)^2`$ attains equality separately for
each initial coefficient. This proves the full conjecture about
[several-variable coefficients in Grinshpan, Section 5](https://www.mathnet.ru/eng/aa788)
and the equivalent [Lyzzaik–Styer determinant inequalities](https://doi.org/10.1090/S0002-9939-1978-0460619-7).
These are one result. [Goodman's 1948 conjecture](https://doi.org/10.1090/S0002-9947-1948-0023910-X)
for all multivalent analytic functions remains open here.

## Proof and checks

The [all-degree proof](all-degrees.md) uses a generating function for
the first column of the coefficient problem. A weighted sum of squares
controls products in its logarithmic expansion. For a single factor
the [corrected argument](all-degrees-audit.md#correction-of-18-december-2026)
uses the area theorem and Robertson's inequality. The proof also uses
the quadratic, cubic and linear estimates below.

The [audit](all-degrees-audit.md) records the sources, attribution
and scope. Run `python3 -B check_energy.py` from this directory to
check all 776 finite comparisons, the square-root calculation,
and sample identities for the evolution and its adjoint. The
[verification guide](../../docs/verification.md) lists the full
set of checks.

## Earlier results and ingredients

The [large-degree proof](large-degrees.md) uses both expansions
of the determinant. A [two-variable estimate](band.md) treats
indices close to the degree. For the middle range, [splitting
the inverse flow](smoothing.md) allows repeated finite differences
to control the cancellation where the alternating terms are largest.

The [quadratic proof](quadratic.md) estimates a third difference
using the reciprocal square root of the univalent function divided by
its argument. The [cubic proof](cubic.md) exploits the slack in
that estimate. The [near-diagonal proof](diagonal.md) uses a
[comparison of consecutive inverse coefficients](deletion.md)
to work down from the highest power. It gives an additional
range growing linearly with the degree for the first column.
The [linear threshold proof](linear.md) extends the
estimate to a split of one part in an ordered composition of $`n`$.
The [inverse calculation](inverse.md) lets the argument keep the
cancellation between adjacent powers.

The [source and verification record](audit.md) explains the scope
of earlier claims and the exact arithmetic in the
[quadratic](check_quadratic.py), [linear](check_linear.py),
[deletion](check_deletion.py) and [large-degree](check_degree.py) checks.
[Open problem and research history](https://github.com/1337isnot1337/solved-conjectures/issues/1516)

## Partial Lean verification

Lean checks the [sharp weights](../../lean/Conjectures/GrinshpanPolynomial.lean)
and the [corrected estimate](../../lean/Conjectures/GrinshpanRemoval.lean).
The [coefficient bound](../../lean/Conjectures/GrinshpanMain.lean)
still assumes the analytic representation, the coefficient majorizations
and the estimates outside the central range. The
[verification record](../../docs/verification/shared-lean-20261218.md#grinshpanmain)
lists the checked steps and remaining hypotheses. The written proof has
author review only. No independent review or external refereeing.

<details>
<summary>Citing this result</summary>

If you use these estimates, please credit Cinna Davis and the AI
research contributors identified in the [all-degree audit](all-degrees-audit.md) and [earlier source record](audit.md).
Cite [Cinna Davis](https://itsdavis.com/) and the specific
[proof or check](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/goodman-multivalent)
you used, along with the original problem. For author context,
[GitHub](https://github.com/1337isnot1337) and
[X](https://x.com/1337isnot1337) are available.

</details>
