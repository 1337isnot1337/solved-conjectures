# The diameter-three defect

[Proof](ENTROPY.md) · [Finite check](check.py) · [Issue #1499](https://github.com/1337isnot1337/solved-conjectures/issues/1499)

[On p. 21 of Garbe, An improved Moore bound for girths seven and eleven](https://arxiv.org/pdf/2611.26037#page=21), the outstanding question is an unconditional **linear** lower bound for the defect of graphs of maximum degree $`d`$ and diameter at most three. Theorem 1.3 gives a square-root lower bound. A difficulty is that the defect graph may have parallel edges. The simple-graph argument for girth seven then loses control of the sum of squares of the entries of the defect matrix.

The [entropy argument](ENTROPY.md) bounds this second moment by counting six-cycles with all three opposite pairs above a threshold. Together with Garbe's shifted determinant it gives a defect of at least $`(1-o(1))(d/8)^{3/4}`$. **The linear question remains open here.** The [different fixed-radius questions](https://github.com/1337isnot1337/solved-conjectures/issues/1415) ask only for power bounds, and at diameter three this was already known.

## Sources and priority

The spectral part adapts Sections 3 and 4 of [Garbe, arXiv:2611.26037v1](https://arxiv.org/abs/2611.26037v1). In particular the integral determinant, the shift at the middle cluster and the comparison of outer and middle error energy come from that work. The new step here is to control arbitrary path multiplicities by the support entropy of a cyclically invariant family of six-cycles. The entropy facts used are the chain rule, monotonicity under conditioning and the support-size bound.

The [Moore-gap screen](https://github.com/1337isnot1337/solved-conjectures/blob/7118a11f8d6509bf8f52eb649734989b5d0ab2d3/results/moore-fixed-radius/SOURCES.md) includes the article identifier, related references and repository coverage. Additional searches on 11 December 2026 used diameter three, linear defect, Moore bound, multiplicity, Garbe and degree–diameter. No existing unconditional linear or three-quarter power bound was found. This is a bounded search, subject to the coverage limits in the linked audit. I rechecked the project at main `68cd93d75` and research `3e4a5f0c0`, issue and PR searches including closed work, and recent coordination and reservations. The only matching work was our own proposal in #1415.

## Checks

The proof is written. It has no independent review or Lean verification. The supplementary command `python3 -B check.py` enumerates actual nonbacktracking walks and simple ordered six-cycles on cycles, the Petersen graph and two projective plane incidence graphs. It tests the opposite-pair count, discards at every integer threshold through one past the maximum entry, and checks the entropy inequality in integer form.

I checked that the argument uses every ordered pair including the diagonal, distinguishes a pair at distance two from one at distance three, and restricts all three opposite pairs to retain cyclic invariance. In the determinant step the principal eigenvalue is separated before taking the geometric mean. The outer-to-middle ratio is controlled to better than order $`1/\log d`$ so the exponent error does not affect the leading constant.
