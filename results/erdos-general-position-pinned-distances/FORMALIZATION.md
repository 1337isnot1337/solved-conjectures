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

The archived run required 23 named endpoints. Its receipt lists every source hash and command. [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/erdos-general-position-pinned-distances/verification/general-position/receipt.json) · [Audit source](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/erdos-general-position-pinned-distances/verification/general-position/TargetAudit.lean).

## Arbitrary collinearities

The clean Lean 4.35.0 build and stock kernel replay passed for all 150 modules. The audit covered all 1,787 project declarations, including 1,393 theorems, and found only `propext`, `Classical.choice`, and `Quot.sound`. [Full receipt and source hashes](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/erdos-general-position-pinned-distances/verification/complete/receipt.json) · [Audit source](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/erdos-general-position-pinned-distances/verification/complete/TargetAudit.lean).

The revised manuscript follows the Lean proof through the finite descent. The statement comparison derives Formal Conjectures part (ii) directly from the completed theorem. [Written proof](ARBITRARY-COLLINEARITIES.md) · [Catalogue statement in Lean](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/erdos-general-position-pinned-distances/verification/complete/MissionMatch.lean).

Lean proves the strict mean and single-pin bounds when no four sites lie on a circle, allowing arbitrary collinearities. The declaration `meanGap` combines this result with the no-three-collinear theorem using a common positive improvement and cutoff. The weaker condition on circles centered at a site remains open. [Proof of the no-four and combined theorems](../../lean/Conjectures/ErdosPinnedDistanceTheorem.lean) · [Formalization issue](https://github.com/1337isnot1337/solved-conjectures/issues/1247).

The companion theorem `erdos_one_third_geometric` proves both strict inequalities with Erdős’s factor $`(1+c)/3`$. It counts the set of distinct positive distances and uses Mathlib’s collinearity and concyclicity predicates on three- and four-point subsets. The same $`c>0`$ and size cutoff apply to both inequalities. [Statement comparison](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/results/erdos-general-position-pinned-distances/verification/statement/GeometricStatement.lean) · [Erdős, p. 168, displays (3) and (5)](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2).

The independent check of this geometric statement audited all 1,800 declarations (1,404 theorems) in its 151 project modules. The stock Lean kernel replayed each module. The axiom audit allowed only `propext`, `Classical.choice`, and `Quot.sound`. [Source hashes and verification scope](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/results/erdos-general-position-pinned-distances/verification/statement/receipt.json).

### Proof of the extension

| Part of the arbitrary-collinearity proof | Lean endpoint and scope |
| --- | --- |
| Local three-base count | `local_three_base_bound_explicit` counts actual planar good quadruples for arbitrary pin and base subsets. The proof derives the point–line incidence bound using the crossing lemma and sums dyadic carrier estimates. [Local estimate](../../lean/Conjectures/ErdosPinnedDistanceIncidenceLocal.lean) · [Point–line bound](../../lean/Conjectures/ErdosPinnedDistanceIncidenceST.lean). |
| Appendix A | `mixedLine_power_saving_rpow` bounds ordered mixed incidences by $`47n^{2-1/38}`$. Distinct pairs of rational functions have at most eight common outputs. A rank grid and Cauchy–Schwarz convert this intersection bound into the stated error. If a line contains at least $`\alpha n`$ sites, `collinear_density_gain` gives every gain below $`\alpha^2/6`$ over one third for the average and for a pin. [Quantitative bounds](../../lean/Conjectures/ErdosPinnedDistanceLineDensity.lean) · [Plane estimate](../../lean/Conjectures/ErdosPinnedDistanceIncidencePlane.lean) · [Polynomial intersections](../../lean/Conjectures/ErdosPinnedDistanceIncidenceIntersections.lean) · [Appendix A audit](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/results/erdos-general-position-pinned-distances/verification/line-density/receipt.json). |
| Farthest-site sampling | `HullSampling.farthest_sample_moment` bounds the full-sample conflict moment by a multiple of the expected half-sample hull size. It uses finite sampling without replacement, a clipping frame, and geometric deletion certificates. The expected hull fraction for independent draws has a uniform positive lower limit for each fixed sample size of at least 14. [Finite sampling theorem](../../lean/Conjectures/ErdosPinnedDistanceHullEstimate.lean) · [Independent sampling review and Lean statement](verification/sampling/README.md). |
| Appendix B | `euclidean_carrier_family_bound` bounds the number of target lines as a function of the reflected-partner density under the stated comparability and source-orientation assumptions. The proof extracts a small-doubling subset using four-edge paths and counts rich rays in a common product of coordinate sets. [Euclidean statement](../../lean/Conjectures/ErdosPinnedDistanceCarrierFamily.lean) · [Small-doubling extraction](../../lean/Conjectures/ErdosPinnedDistanceCarrierDoubling.lean). |
| Appendix C | `comparable_good_marked_mass` bounds the marked mass for the actual finite three-base fibers under weight and error hypotheses. [Marked probability estimate](../../lean/Conjectures/ErdosPinnedDistanceCarrierMarks.lean). |
| Rescaling at an atom | `shrinking_disk_atom_mass` extracts disks whose mass and threefold enlargement converge to the atom mass. For a finite child disk, `disk_child_exceptionalPairs` bounds the new exceptional pairs by the old ones plus three times the child size times the annulus size. [Weak convergence](../../lean/Conjectures/ErdosPinnedDistanceAtomMass.lean) · [Finite disk estimate](../../lean/Conjectures/ErdosPinnedDistanceAtomChildren.lean). |
| Extracting a positive-mass chain | `exists_closed_chain_of_empirical` passes a positive fraction of mutually comparable sampled ranks to a closed chain of positive limiting measure when the complete empirical rank measures converge. [Rank-law extraction](../../lean/Conjectures/ErdosPinnedDistanceRankLimit.lean). |

The final descent starts with a closed chain of positive limiting mass. Every node preserving the chain inequality has a child whose rank interval shrinks by a fixed factor. A positive lower bound on the interval width gives a contradiction after finitely many steps. [Root chain](../../lean/Conjectures/ErdosPinnedDistanceHullMarkedRoot.lean) · [Child construction](../../lean/Conjectures/ErdosPinnedDistanceDescentStep.lean) · [Width lower bound](../../lean/Conjectures/ErdosPinnedDistanceDescentStop.lean) · [Finite iteration](../../lean/Conjectures/ErdosPinnedDistanceDescentNode.lean).

An earlier independent source rebuild and stock kernel replay covered the first 55 modules of the extension. The audit included all 833 declarations, of which 628 are theorems, with the same three-axiom allowlist. [Extension checkpoint receipt](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/results/erdos-general-position-pinned-distances/verification/no-four-checkpoint/receipt.json).

To rebuild and replay the completed proof and then check the statement in Erdős’s notation, run from the repository root

```bash
python3 scripts/verify_lean_target.py --root Conjectures.ErdosPinnedDistanceTheorem \
  --require ErdosPinnedDistances.meanGap --require ErdosPinnedDistances.erdos_654_one_third \
  --out /tmp/pinned-distance-complete
(cd lean && lake env lean -DwarningAsError=true \
  ../results/erdos-general-position-pinned-distances/verification/statement/GeometricStatement.lean)
```
