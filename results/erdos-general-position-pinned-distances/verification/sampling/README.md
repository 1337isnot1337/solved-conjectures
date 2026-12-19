# Independent check of farthest-site sampling

Worker 7 reviewed the step from a finite planar configuration to a limiting rank distribution with a closed chain of positive mass. The hypothesis is a sequence with no four cocircular sites, sizes tending to infinity, and a vanishing fraction of exceptional pin–base pairs. Collinear triples are allowed in the ambient configurations. [Published sampling argument](https://github.com/1337isnot1337/solved-conjectures/blob/a686a1a98daca0a9de3dc8072aae5848d7dd1aa1/results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md#farthest-site-sampling-forces-many-convex-hull-vertices) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1247).

| Step | What was checked |
| --- | --- |
| Farthest cells and deletion | Every ambient pin belongs to a piece. Five retained sites suffice to preserve a piece under deletion. In a regular sample there are at most 152 pieces per hull vertex, including ties. [Pieces](../../../../lean/Conjectures/ErdosPinnedDistanceHullPieces.lean) · [Count](../../../../lean/Conjectures/ErdosPinnedDistanceHullComplexity.lean). |
| Uniform subsets | The full sample is a uniform subset of size $2m$. Retaining a certificate in a uniform half and counting extensions that miss the conflict set bounds its second and fourth moments. The estimate uses $m\ge14$. [Conflict moments](../../../../lean/Conjectures/ErdosPinnedDistanceHullEstimate.lean). |
| Ambient pins and regular samples | Fix the full sample, then assign **every ambient pin** to a piece. The assignment fractions sum to one. This is needed for Hölder’s inequality. The maximum line fraction tends to zero, so the irregular-sample error vanishes for fixed $m$. [Pin assignment](../../../../lean/Conjectures/ErdosPinnedDistanceHullLocal.lean) · [Regularity and hull fraction](../../../../lean/Conjectures/ErdosPinnedDistanceHullUniform.lean). |
| Independent draws | Once $n\ge 2m^2$, distinct tuples contribute at least half the uniform subset expectation for a nonnegative statistic. The comparison file proves the manuscript’s positive lower limit for the expected number of hull vertices divided by $m$ under the actual product probability law. One positive constant works for every fixed $m\ge14$. [Finite sampling comparison](../../../../lean/Conjectures/ErdosPinnedDistanceHullIndependent.lean) · [Product-law theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/results/erdos-general-position-pinned-distances/verification/sampling/SamplingMatch.lean). |
| Limiting chain | For unbounded sample sizes one sector retains a positive expected chain fraction. Closedness transfers that lower bound to the limiting product laws. The empirical measure of selected chains then yields a closed chain of positive mass for the population rank law. [Root rank laws](../../../../lean/Conjectures/ErdosPinnedDistanceHullRootRanks.lean) · [Chain extraction](../../../../lean/Conjectures/ErdosPinnedDistanceLongChain.lean) · [Root theorem](../../../../lean/Conjectures/ErdosPinnedDistanceHullMarkedRoot.lean). |

The checked sources match [research commit d30cbe57e](https://github.com/1337isnot1337/solved-conjectures/commit/d30cbe57e09637d897a578d94701c0a3aa54e92f). The independent run rebuilt the 82 project modules imported by `Conjectures.ErdosPinnedDistanceHullMarkedRoot` with warnings as errors. It audited 1,073 declarations, including 816 theorems. The receipt records the source hashes and stock-kernel replay. The additional product-law comparison compiled and replayed separately. Its axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`. [Root-chain receipt](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/results/erdos-general-position-pinned-distances/verification/sampling/receipt.json) · [Audit source](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/results/erdos-general-position-pinned-distances/verification/sampling/TargetAudit.lean).

To reproduce the root-chain check from the repository root, run

```bash
python3 scripts/verify_lean_target.py \
  --root Conjectures.ErdosPinnedDistanceHullMarkedRoot \
  --require ErdosPinnedDistances.HullSampling.exists_marked_root \
  --require ErdosPinnedDistances.positive_chain_of_iid \
  --out /tmp/pinned-root-chain
```

To check the independent-sampling statement in the same build, run

```bash
cd lean
lake env lean -j1 -DwarningAsError=true \
  ../results/erdos-general-position-pinned-distances/verification/sampling/SamplingMatch.lean
```
