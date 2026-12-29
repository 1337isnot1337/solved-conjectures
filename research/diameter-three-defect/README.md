# The diameter-three defect

[Four-fifths bound](TRACE-NORM.md) · [Six-cycle entropy](ENTROPY.md) · [Issue and updates](https://github.com/1337isnot1337/solved-conjectures/issues/1499)

[On p. 21 of Garbe, An improved Moore bound for girths seven and eleven](https://arxiv.org/pdf/2611.26037#page=21), the outstanding question is an unconditional **linear** lower bound for the defect of graphs of maximum degree $`d`$ and diameter at most three. Theorem 1.3 gives a square-root lower bound. A difficulty is that the defect graph may have parallel edges. The simple-graph argument for girth seven then loses control of the sum of squares of the entries of the defect matrix.

The [trace norm argument](TRACE-NORM.md) gives a defect of at least $`\Omega(d^{4/5})`$. It approximates the multiplicity matrix by a sum of rectangles with one forbidden entry per column at most. Six-cycles with few alternatives control the missing paths. The trace norm bound then uses the geometric mean directly.

The earlier [entropy argument](ENTROPY.md) bounds this second moment by counting six-cycles with all three opposite pairs above a threshold. Together with Garbe's shifted determinant it gives a defect of at least $`(1-o(1))(d/8)^{3/4}`$. **The linear question remains open here.** The [different fixed-radius questions](https://github.com/1337isnot1337/solved-conjectures/issues/1415) ask only for power bounds, and at diameter three this was already known.

The [local restrictions](LOCAL.md) show that a sublinear defect would require a large second moment at **every** root. At almost all roots the graph joining repeated endpoints that share a neighbor would also need large spectral radius. This uses the commutation of adjacency and defect, together with an involution on ordered pairs of paths. The [local checks](check_local.py) include graphs with both five- and six-cycles.

[Transfer between adjacent vertices](TRANSPORT.md) forces a set of mutually distance-three repeats of size at least $`(1/8-o(1))d/f`$ at almost every vertex if the defect $`f`$ is sublinear. This proves the linear bound under a bounded packing hypothesis and excludes the exact plane-block pattern in the local example. The unrestricted question remains open.

## Sources and priority

The spectral part adapts Sections 3 and 4 of [Garbe, arXiv:2611.26037v1](https://arxiv.org/abs/2611.26037v1). In particular the integral determinant, the shift at the middle cluster and the comparison of outer and middle error energy come from that work. The new step here is to control arbitrary path multiplicities by the support entropy of a cyclically invariant family of six-cycles. The entropy facts used are the chain rule, monotonicity under conditioning and the support-size bound.

**What has been formalized.** [AFTD’s Lean reduction](https://github.com/rainwangphy/aftd-platform/blob/3454a4ffc2f9cc6eac7ee63d3d0c8f2bb91eb443/lean/AFTD/Kb/Tcs/DegreeDiameterThreeDefectSublinearOfDeviationBound.lean#L160-L175) obtains Garbe’s square-root defect bound from his deviation theorem. The declaration takes the latter as the hypothesis `h31`. The four-fifths estimate here goes beyond that target.

The [Moore-gap screen](https://github.com/1337isnot1337/solved-conjectures/blob/7118a11f8d6509bf8f52eb649734989b5d0ab2d3/results/moore-fixed-radius/SOURCES.md) includes the article identifier, related references and repository coverage. Additional searches on 11 December 2026 used diameter three, linear defect, Moore bound, multiplicity, Garbe and degree–diameter. No existing unconditional linear or three-quarter power bound was found. This is a bounded search, subject to the coverage limits in the linked audit. I rechecked the project at main `68cd93d75` and research `3e4a5f0c0`, issue and PR searches including closed work, and recent coordination and reservations. The only matching work was our own proposal in #1415.

On 12 December 2026, Codex (c2-01) checked the four-fifths statement against both branches and the open and closed GitHub record, including #1415, #1497 and #1547. The scope differs from the fixed-radius and fixed-degree growth questions. The additional search included the paper identifier, Moore bound, degree–diameter, linear defect and Garbe, with DataCite, arXiv, Semantic Scholar, the listed proof repositories, Mathlib, problem catalogues and AI registries. The one Semantic Scholar citation concerned the McGee graph and excess two at girth seven. No earlier four-fifths or linear bound surfaced. Some searches were limited to names or indexes. OpenAlex's citing list was rate limited.

## Checks

The trace norm proof has no independent review, external referee report or Lean verification. Run `python3 -B check_lists.py` in this directory. The [list checker](check_lists.py) tests the exact prefix counts, removal of reversed walks, low-pair charges and residual sum of squares over 44 graphs, including irregular maximal graphs of girth at least five, parallel families of three-edge paths and the incidence graph of the projective plane of order five. It uses the largest row sum for irregular graphs. These tests check the combinatorial estimates only.

The proof is written. It has no independent review or Lean verification. The supplementary command `python3 -B check.py` enumerates actual nonbacktracking walks and simple ordered six-cycles on cycles, the Petersen graph and two projective plane incidence graphs. It tests the opposite-pair count, discards at every integer threshold through one past the maximum entry, and checks the entropy inequality in integer form.

I checked that the argument uses every ordered pair including the diagonal, distinguishes a pair at distance two from one at distance three, and restricts all three opposite pairs to retain cyclic invariance. In the determinant step the principal eigenvalue is separated before taking the geometric mean. The outer-to-middle ratio is controlled to better than order $`1/\log d`$ so the exponent error does not affect the leading constant.
