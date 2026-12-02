# Rank-row audit: old path certificates withdrawn

**Erdős #217, issue #1188. Correction.** While testing separated square centers, the old rank-and-base checker reported a contradiction for a square-band relaxation that the edge counts should allow. This exposed an error in the rank coefficient, not a square obstruction.

## Error and fix

A local degree pattern is represented by one variable. In a rank category where a cloud can have two higher-numbered neighbor clouds, the same variable can contribute edges to both pairs. The old rank row stored the last contribution instead of adding both. For example, at cloud 0 with neighbors 1 and 2, the local degree vector $`(1,2)`$ contributes one edge on 01 and two on 02, hence three in the rank row. The old code stored two. Each pair-specific row was correct, but the lower rank inequality could eliminate legally counted realizations.

The corrected [generator](path-band-check.py) adds all pair contributions. It includes a regression check for the two-outgoing-pair example above. The old exact arithmetic only proved infeasibility of the erroneous inequalities, not the claimed geometric exclusion.

## Affected conclusions

- Withdraw the [distinct-medium path obstruction](four-cloud-path-certificate.md), and therefore the assertion that the entire near-balanced unequal-gap two-by-two case was excluded. The earlier combinatorial reduction to a path or matching pattern is separate.
- Withdraw all five [medium projection atom certificates](four-cloud-medium-atoms.md) for the path model. The geometric deduction of a degree-one cap from a diffuse projection is independent and still valid.
- Withdraw the [exact medium-overlap bound](four-cloud-equal-gap-mixing.md) for the path branch. Its separate analytic matching-branch calculation is not affected.

The old weights have negative separation margins against the corrected rows. I reran a floating-point feasibility check, with the original variable boxes and loss allowances, for the distinct-medium case and for all five capped-medium cases. All six returned feasible; this is a diagnostic about the corrected **relaxations**, not a geometric witness. The square relaxation with all external target caps also returned feasible. There is no square result from this experiment.

## Exact checks that still pass

These three later certificates are unchanged: in their allowed categories each source cloud is the lower-numbered endpoint of at most one edge, so the overwritten coefficient was never needed. I nevertheless reran all three with the corrected generator in standard-library mode.

| Verifier | Verified exact margin |
| --- | --- |
| [Non-progression collinear star](verify-collinear-star.py) | $`375593127021/800000`$ |
| [Triple sharing in the collinear progression](verify-collinear-triple.py) | $`294554752711/30000000`$ |
| [Axial atoms in the collinear progression](verify-collinear-axial-atoms.py) | $`27527784551491/30000000`$ |

The subsequent separated balanced matching-palette exclusion uses the analytic saturation, extreme-offset and scale-selection arguments. It does not invoke any of the withdrawn certificates. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) is still open.
