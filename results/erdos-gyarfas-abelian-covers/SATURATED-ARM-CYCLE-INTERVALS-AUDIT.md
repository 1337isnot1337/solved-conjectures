# Audit: cycle intervals on saturated arms

## Exact scope

See [the proof](SATURATED-ARM-CYCLE-INTERVALS.md). The underlying target is [Erdős problem 64](https://www.erdosproblems.com/64): every finite simple graph of minimum degree at least three has a cycle of power-of-two length. This result concerns a specified minimum conformal odd subdivision of K₃,₃ in a cubic bipartite graph, with an exterior perfect matching and actual saturation on selected arms. The proof gives an exact interval inclusion for arbitrary odd lengths under the cross-corner condition. Uniform-length conclusions are applications, not the whole result. There is no unconditional resolution or new global order bound.

## Proof audit

- A length-three alternating ear consumes exactly one matched exterior edge; removing that pair preserves the exterior matching. The removed odd core segment always has an even number of internal vertices, which can be rematched. For the incident comparison check that the shifted branch and three old right endpoints (after swapping colors if necessary) have the correct bipartition. For the nonincident comparison all nine paths are listed.
- The minimal positive within-arm collision gap ensures the intervening ears neither overlap each other nor touch the return block. The full run ends by a backward edge, not a forward suffix; the resulting lone skipped even value is never a power of two. Thus the proof requires exclusion of *all* powers of two, not solely 4 and 8.
- The incident cross-splices bound both start coordinates by three. In the mixed collision, the short ear traversed to close the octagon belongs to the later-start arm at its earlier start. It has a distinct block. This proves an actual simple cycle, not a path-length sum using overlapping interiors.
- Consecutive zigzags yield every gain from zero to w−5 in steps of two; gain zero is already available on the old arm. The compatibility argument establishes the independent choices on different arms. The base branch cycle and endpoint-disjoint interiors ensure that no cycle counts a vertex twice.
- In the uniform application a three-edge branch path lies in both a 4-cycle and a 6-cycle. The three-arm intervals miss 64 at w=11; only the four-arm calculation covers that value. No corresponding statement is claimed at w=5.
- On a saturated arm at least seven edges long, the two uncovered ports have opposite colors; distances w−2 from the required shared branch make the incident residual test work on either side.

## Sources and priority

The repeated same-arm packing method and elementary surgery comparisons come from the earlier [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/5cf7e597ffee354408be16774d1e769e404d30b2) and [odd-subdivision notes](https://github.com/1337isnot1337/solved-conjectures/commit/83b758094e7fa). The conformal odd-subdivision framework is Little's, as stated in [Gorsky–Johanni–Wiederrecht](https://arxiv.org/abs/2408.08128v3). [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) and [Tranquilli](https://arxiv.org/abs/2608.02675) give structural and finite-order results, not a resolution in arbitrary order. The December 13 check searched the full conjecture and K₃,₃ subdivisions, alternating ears and consecutive even cycle intervals; no established exact antecedent to this particular saturation transfer was identified. This is not a priority claim. The broader prior-resolution review and nonaccepted proof claims are recorded on [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296).

## Reproduction

Run `python3 verify_saturated_arm_intervals.py` from this directory with assertions enabled. It constructs the claimed simple paths, materializes all four local overlap configurations and checks the four octagon/quadrilateral witnesses on the original graph, combines the detours in two unequal-arm cycles, and replays the uniform arithmetic. The infinite theorem is the written argument, not the finite checks. This is self-audited; no independent review or Lean verification.

## Defect transfer supplement

The [near-saturated theorem](NEAR-SATURATED-ARM-DEFECT-INTERVALS.md) uses minimum-core splicing rather than the saturation-only packing argument. If same-arm short ears share a block, check the cross-splice between the outside pair for even gaps, and between starts for odd gaps other than three. In the gap-three case the far endpoint return closes the actual octagon. An overlap between incident arms comes only from the mixed (1,3) case. The missing extreme on the later arm makes the deleted start extreme, so the gain loss is at most two, not four. Removing both ends of one run or removing a singleton still obeys this loss bound. The linear deficit follows using separate 4- and 6-cycles in the eight good arms; the two intervals overlap in the even lattice. The supplementary verifier checks finite instances of the arithmetic and does not replace the proof.
