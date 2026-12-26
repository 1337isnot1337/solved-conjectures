# Bétermin’s FCC/BCC cold-spot conjecture

**Earlier work for part of this result.** The case of the checkerboard lattices in dimension at least four was proved earlier by Yu Li and Qihang Wang, Zenodo, registered 22 October 2026, [doi:10.5281/zenodo.23567522](https://doi.org/10.5281/zenodo.23567522). Cite that note for that case. The FCC and BCC cases and the dual lattices are not stated there. [Details](PROOF.md)

For every positive Gaussian scale, the translations minimizing the Gaussian lattice sum of FCC or BCC are exactly the deep holes (points farthest from the lattice). This proves the geometric assertion in [Bétermin’s Remark 5.10](https://doi.org/10.1007/s00365-019-09494-x).

The printed BCC coordinate needs correction: in unscaled cubic coordinates a deep hole is `(1/2, 1/4, 0)`, not `(1/2, 1/2, 0)`. The same proof classifies all minimizing translations of the checkerboard lattices and their duals in every dimension at least three. It does not optimize over lattice shapes.

The BCC case also gives the all-parameter result for the dual type-A lattice in rank three. A separate theta-product argument proves the entire dual type-A family. [All-rank theorem](../../docs/research-results/dual-a-universal-cold-spots/README.md)

- [Complete proof](PROOF.md)
- [Primary sources, priority, and independent audit](AUDIT.md)
- [Supplementary finite diagnostics](verify.py)
- [Discovery and review, issue #371](https://github.com/1337isnot1337/solved-conjectures/issues/371)

The proof does not use numerical testing. Internally reviewed; not externally refereed.

**Lean status:** full. [`BeterminColdSpots.lean`](../../lean/Conjectures/BeterminColdSpots.lean) proves the theorem for both checkerboard families in every dimension at least three and every positive Gaussian scale, with only the standard axioms and no assumed theorem. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [Deep-hole characterization for both checkerboard families](../../integrations/prove2me/missions/betermin-fcc-bcc-cold-spots/goal.lean) · [@vincentmele](https://prove2.me/submissions/9be67af0-56f8-41cc-9473-15d7d4293012) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/betermin-fcc-bcc-cold-spots.lean)

  In every dimension n ≥ 3 and at every positive Gaussian scale, the minimizing translations of the checkerboard lattice and of its dual are exactly their respective deep holes. @vincentmele ported @FarzanAhmedHossain’s Lean proof with Claude Opus 5.6 of the checkerboard and dual results of OpenAI Codex and Cinna Davis. Yu Li and Qihang Wang proved the checkerboard case in dimensions at least four earlier. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/d01c4df8b91eace9681efd61ddbc1a09e5410100/lean/Conjectures/BeterminColdSpots.lean) · [Prior result](https://doi.org/10.5281/zenodo.23567522)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
