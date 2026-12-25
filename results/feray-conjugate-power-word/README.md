# Féray’s conjugate-power word-measure conjectures

**Proved and verified in Lean.** For two independent uniform permutations, the word στσ²τ² approaches uniformity in total variation with distance e⁻¹/(n−1) + O(n⁻²). Its marked cycle has a uniform limit and its ranked normalized cycle lengths converge to Poisson–Dirichlet with parameter one.

- [Complete proof](PROOF.md)
- [Exact leading total variation asymptotic](SHARP-RATE.md)
- [Independent audit and scope](AUDIT.md)
- [Four unconditional Lean theorems](../../lean/Conjectures/FerayWordConclusions.lean)
- [Proof of the character and dimension estimates](MIXING-REDUCTION.md#unconditional-conclusions)
- [Verification commands and receipts](MIXING-REDUCTION.md#verification)
- [Factor counts and cycle bounds](FORMALIZATION.md)
- [Marked-cycle CDF](MIXING-REDUCTION.md#the-cycle-containing-the-marked-point)
- [Ranked cycles and stick breaking](MIXING-REDUCTION.md#ranked-cycles-and-stick-breaking)
- [Fixed-point contribution to the sharp rate](MIXING-REDUCTION.md#the-leading-term-in-total-variation)
- [Lean verification issue #585](https://github.com/1337isnot1337/solved-conjectures/issues/585)
- [Discovery issue #493](https://github.com/1337isnot1337/solved-conjectures/issues/493)

Cinna Davis contributed the [written proof](https://github.com/1337isnot1337/solved-conjectures/commit/04d615ed8a4d64e96ea0540d914038014e9b787f) and the [first Lean lemmas](https://github.com/1337isnot1337/solved-conjectures/commit/042170e34ad7ec622949128fb9f602abffbc4d13) identifying the fibers used in the counting argument. Wade Davis (@WadeDavis) completed the [Lean proof of all four conclusions](https://github.com/1337isnot1337/solved-conjectures/commit/6b40ececdb62f3c5c2d31b5daab39d56165ec535) with OpenAI Codex. These are the two cycle limits, convergence in total variation and its sharp rate.

## Prove2Me submissions

- [Total variation tends to zero for the specified word](../../integrations/prove2me/missions/feray-conjugate-power-mixing/goal.lean) · [Lean port](../../integrations/mission-proofs/live/feray-conjugate-power-mixing.lean) · [@vincentmele](https://prove2.me/theorems/f21bdbd9-4fe2-5809-8f5a-443567f89df0?view=graph) · 2026-12-20. Port of [Solved Conjectures at 63769c62](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b).

For the Prove2Me goal, @vincentmele adapted the proof to Lean 4.33.1 and showed that the platform and repository definitions of total variation agree by reflexivity. The submitted theorem `solution` then applies `total_variation_mixing` for the word στσ²τ².

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
