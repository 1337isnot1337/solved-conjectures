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

The [cubic theorem](cubic.md) treats every index above three for
cubic compositions. It uses the slack in the quadratic theorem and
a third difference in the reverse direction.

The [near-diagonal theorem](diagonal.md) gives all columns at
the first three indices above the degree. For the first column the
proven range grows linearly with the degree. The [deletion
estimate](deletion.md) compares two successive inverse coefficients.
Run `python3 research/goodman-multivalent/check_deletion.py` for
the small exact checks of both probability laws.

The [linear threshold theorem](linear.md) proves every sharp weight
for a polynomial of degree at most $`p`$ in a normalized univalent
function when $`n\ge20(p-1)`$ and $`p\ge2`$. It uses a positive
recurrence for the reciprocal of the inverse function and a weighted
split of one part of a composition of $`n`$. Run
`python3 research/goodman-multivalent/check_linear.py` for the 117
rational comparisons and checks of the splitting weights.

The [earlier large-index theorem](large-indices.md) gave a cubic
cutoff for $`p\ge5`$ and separate cutoffs for degrees two through four.
It also characterizes equality in those ranges. Intermediate indices at
higher degrees and the extension to general analytic multivalent
functions remain open here.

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
