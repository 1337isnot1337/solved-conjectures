# Goodman's coefficient conjecture

[Tracking issue #1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516)
· [Sources and scope](audit.md)

**Status on research.** Written partial result, self-checked. It has
no independent review or Lean verification. The full conjecture remains
open in this work.

For an analytic function with valence at most $`p`$ in the disk, Goodman
proposed sharp upper bounds for the modulus of each Taylor coefficient
after the first $`p`$, in terms of the moduli of those first coefficients.

The [quadratic theorem](quadratic.md) gives the sharp bound for
every quadratic polynomial in a univalent function, at **all** indices
above two. A third difference and a square integral in the Loewner
parameter replace the earlier degree-two cutoff. Run
`python3 research/goodman-multivalent/check_quadratic.py` from the
repository root for the fifteen rational comparisons in the proof.

The [large-index theorem](large-indices.md) gives the exact proposed
bound for $`P\circ f`$, with $`f`$ normalized univalent and $`\deg P\le p`$,
uniformly in $`P,f`$ for sufficiently large index $`n`$. In particular
$`n\ge2000p^3`$ suffices for $`p\ge5`$. For $`p=3,4`$ the respective
cutoffs are $`10^{13}`$ and $`64\,000\,000`$. The
coefficients of the bound are attained by polynomials in the Koebe
function. Low indices at higher degrees and more general analytic maps
require further work.

The proof needs cancellation. Bounding each summand of the
Lyzzaik–Styer determinant separately by its Koebe modulus loses the
sharp constant. The argument compares the losses at two consecutive
powers by splitting a part in a random composition of $`n`$. Robertson's
inequality connects the phases before and after that split.

- The [inverse coefficient estimate](inverse.md) uses a fractional
  power and the ordered integrals of the radial Loewner equation.
- The [square-root estimate](root-estimate.md) bounds the error for
  parts close to the entire index.
- The [first variation calculation](variation.md) treats a separate
  test at Koebe, valid at every index.
- Run `python3 research/goodman-multivalent/check_bounds.py` from the
  repository root for the exact rational checks of the cutoffs and
  finite checks of the weights, half powers and splitting law.
  These checks do not verify the analytic inequalities.
