# Lean coverage of Erdős’s one-third pinned-distance conjecture

For every sufficiently large finite set of points in the Euclidean plane with no three collinear, the mean number of distinct positive distances from a site exceeds one third of the set size by an absolute positive proportion. The same proportion works for the maximum. Lean proves this for unrestricted circle multiplicities. The theorem gives existence of both constants. [Theorem statement](../../lean/Conjectures/ErdosPinnedDistance.lean) · [Written proof](PROOF.md).

| Step in the written proof | Checked Lean declarations |
| --- | --- |
| Count ordered isosceles triangles in two ways and bound the deviation from classes of size three | `isosceles_double_count`, `squared_defect_le`, `counterexample_sequence` |
| Count the two ordered completions and control all six pair marginals | `quadrupleCount_eq`, `pinBase_discrepancy`, `baseBase_discrepancy` |
| Normalize a smallest disk, discard its far tail, extract a joint law on a compact disk, and identify each pair law with the independent product | `smallest_covering_disk`, `threefold_disk_tail`, `noThree_compact_limit` |
| Exclude finite support and a circle together with its center | `finite_diameter_obstruction`, `LimitLaw.distinct_bases`, `LimitLaw.normality_impossible` |
| Center the paraboloid lift, prove its covariance positive definite, whiten it, and force support normality | `LimitLaw.covariance_posDef`, `LimitLaw.whitened_support_parallel` |
| Classify the normal points of the quartic and rule out the limiting law | `normalSet_finite_or_circle`, `LimitLaw.impossible_of_compact_support` |
| Derive the strict average bound and select a pin with the same improvement | `noThree_meanGap`, `large_pin_of_mean`, `erdos_1987_general_position` |

The written argument follows Lean's two-dimensional Gram determinant proof of the diameter lemma and its elimination in the original coordinates for the quartic. On 2 December 2026 a second project agent compared the revised proof with the declarations above, including normalization, pair marginals, covariance, and the quantifiers in the final theorem. [Diameter proof](../../lean/Conjectures/ErdosPinnedDistanceDiameter.lean) · [Quartic elimination](../../lean/Conjectures/ErdosPinnedDistanceParaboloid.lean) · [Compactness](../../lean/Conjectures/ErdosPinnedDistanceWeakCompact.lean) · [Covariance](../../lean/Conjectures/ErdosPinnedDistanceCovariance.lean).

## Verification

The target check rebuilt all 22 project modules in the import closure with warnings treated as errors, audited all 270 declarations (216 theorems), and replayed the closure using the stock Lean kernel. Its axiom allowlist was `propext`, `Classical.choice`, and `Quot.sound`. From the repository root, after installing the pinned Lean and mathlib dependencies, run

```bash
python3 scripts/verify_lean_target.py --root Conjectures.ErdosPinnedDistance \
  --require ErdosPinnedDistances.erdos_1987_general_position \
  --require ErdosPinnedDistances.meanGap_iff_noFour --out /tmp/pinned-distance-audit
```

The archived run required 23 named endpoints. Its receipt lists every source hash and command. [Receipt](verification/general-position/receipt.json) · [Audit source](verification/general-position/TargetAudit.lean).

## Arbitrary collinearities

The combined target allows either no three collinear or no four cocircular. Lean verifies that the combined target is equivalent to the remaining no-four-cocircular mean gap, with arbitrary collinearities. The exact slack identity and the collinearity of pairs with a common perpendicular bisector are also checked. The full positive gap under this hypothesis remains open in Lean. The site-centered condition in the landing page is a separate open question. [Combined statement comparison](verification/general-position/MissionMatch.lean) · [Reduction](../../lean/Conjectures/ErdosPinnedDistance.lean) · [Slack identity](../../lean/Conjectures/ErdosPinnedDistances.lean) · [Reflection lemma](../../lean/Conjectures/ErdosPinnedDistanceGeometry.lean) · [Formalization issue](https://github.com/1337isnot1337/solved-conjectures/issues/1247).
