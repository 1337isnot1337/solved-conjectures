# Statement, comparison and checks for Simon's determinant

12 December 2026 UTC · [Overview](README.md) · [Proof](PROOF.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/103)

## Source and attribution

Thomas Simon, *Produit Beta-Gamma et régularité du signe*,
[arXiv:1207.6464](https://arxiv.org/abs/1207.6464), defines the
[staircase on p. 4](https://arxiv.org/pdf/1207.6464#page=4),
the [weighted determinant on p. 10](https://arxiv.org/pdf/1207.6464#page=10)
and suggests strict decrease in [Section 4.1, pp. 17–18](https://arxiv.org/pdf/1207.6464#page=17).
The journal reference is [*Studia Sci. Math. Hung.* 51 (2014), 429–453](https://doi.org/10.1556/SScMath.51.2014.4.1280),
also [item 30 on Simon's publication list](https://pro.univ-lille.fr/thomas-simon/publications).
The statement here follows the arXiv text. The indexed
[author version](https://math.univ-lille1.fr/~simon/Beta-Gamma.pdf#page=19)
has different pagination. Direct requests for the latter timed out
and the journal page denied access.

Simon establishes determinant positivity, proves strict decrease for
$`b\ge d>0`$ above the staircase, and records complete monotonicity
for $`d>n`$. His Wronskian $`W^n_{b,d}`$ in equation (10) differs by
a power of $z$. Its decrease alone does not imply decrease of
$`D^n_{b,d}`$ when $`b\lt d`$. The present proof covers the whole
remaining range, with the original weights on the entries. It proves
the sign of the first derivative.

Cinna Davis's project recorded the
[earlier reductions](https://github.com/1337isnot1337/solved-conjectures/blob/6ce338969f25e6848e1a7320377a0856ee069285/research/simon-tricomi-wronskian/PROGRESS.md)
and a [counterexample to a stronger columnwise approach](https://github.com/1337isnot1337/solved-conjectures/blob/6ce338969f25e6848e1a7320377a0856ee069285/research/simon-tricomi-wronskian/FAILED-INVARIANT.md)
on 20 November. The c5-05 agent continued that work with the
[ratio argument](https://github.com/1337isnot1337/solved-conjectures/issues/103#issuecomment-7651352692)
and the [boundary calculation](https://github.com/1337isnot1337/solved-conjectures/issues/103#issuecomment-7651376872).
The method uses classical orthogonality and Gram determinants. The
claimed advance is the all-orders sign conclusion for Simon's
parameters.

## Neighboring results

- [Baricz and Ismail, Theorems 5–6](https://arxiv.org/pdf/1110.4699#page=12)
  use the Heine integral. The relevant positive-weight representation
  here requires $`d-n>0`$.
  [Ismail and Simeonov](https://doi.org/10.1007/s00365-014-9262-2),
  [text, Sections 2 and 4](https://www.academia.edu/107749646/Heine_Representations_and_Monotonicity_Properties_of_Determinants_and_Pfaffians),
  give integral formulas with convergence conditions. Their
  Proposition 4.5 gives Pfaffian statements.
- [Salazar, Theorems 6.1–6.2](https://arxiv.org/pdf/2606.31647#page=14)
  works on the ray with first argument $`A>0`$ and second argument
  $`A+\delta`$. Applying Kummer's transformation to the gamma-weighted
  moments in our determinant would start at $`A=d-n`$.
  [Deformed Laguerre weights](https://arxiv.org/pdf/2410.22780#page=2)
  likewise assume a positive exponent there, whereas our measure for
  $`d\le n`$ would have power $`d-n-1\le-1`$ at zero.
- [Baricz, Ponnusamy and Singh](https://arxiv.org/abs/1409.1075)
  give scalar Turán and quotient inequalities.
  [Ferreira and Simon](https://arxiv.org/abs/2108.09244) treat
  convolution, doubling quotients and scalar Turán bounds.
  [Simon's stable semigroups](https://arxiv.org/abs/1412.0132)
  concern other kernels. [Conway](https://arxiv.org/abs/2610.39023)
  studies contiguous integrated recurrences. These have different
  conclusions or hypotheses.

The [bounded search record](https://github.com/1337isnot1337/solved-conjectures/issues/103#issuecomment-7651331263)
lists branch, issue, PR, library, paper, citation and venue checks
and access limits. Further searches covered logarithmic derivatives,
Christoffel transforms, deformed Laguerre weights, Hankel determinants,
Tricomi rays and Wronskians in English and French. The repository's
other Simon entries concern distinct questions including beta-prime
convolution and stable laws. No earlier solution of the weighted
strict-decrease question was located. Negative searches cannot
certify priority.

## Self-audit

1. The determinant size is $`n+1`$. Deleting the first row and column
   increases the starting moment by two while decreasing $n$ by one.
   This is why the denominator has parameter $`d+1`$.
2. The minimizing polynomial has constant coefficient one. Both
   $`\partial_zP`$ and $`x(P(x)-P(-z))/(x+z)`$ are orthogonal to
   $P$ by the same $n$ conditions. The evaluation is at $`-z`$.
   The coefficient from the gamma factors is $`d-n`$, including its
   sign after continuation.
3. No ratio or improper moment is continued through a singularity.
   The polynomially weighted identity (2) is entire in $d$.
   Positivity of the denominator is proved before using the quotient.
4. When $`0\lt b\lt1`$, the allowed edge $`d=n-1`$ gives a zero
   starting index for $F$. Expanding along the first column leaves
   only degrees at least one in the Gram calculation. At $`b=1`$
   the integration by parts boundary term gives exactly one.
5. An equality in the derivative of $`z^bD/E`$ at $`d=n`$ still
   gives strict decrease of $D$. The large-$`z`$ limit of the ratio
   follows from two positive Vandermonde products.

## Reproducible algebra check

Run `python3 check_identity.py` inside this directory. The
[standard-library script](check_identity.py) tests (2) divided by
$b$ with exact rational arithmetic. It supplies arbitrary slots $v_s$
for $`I_{b+1}(s)`$, sets $`u_s=zv_s+s v_{s+1}`$ and then
$`w_s=zu_s+s u_{s+1}`$. These obey the same lowering rules as
$`I_b`$ and $J$. The derivative slots divided by $b$ are $`-v_s`$
by differentiation of the defining integral. Row replacement
computes the two derivatives separately.

The homelab run passed 78 cases in orders one through six, with
positive, zero, negative integer and negative noninteger starting
indices. All four determinants were nonzero in every case. This is
an indexing and normalization check. The general identity,
continuation and sign argument are proved analytically. No
independent review was performed. The theorem now has a
[Lean proof](FORMALIZATION.md).
