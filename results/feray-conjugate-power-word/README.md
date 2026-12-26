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

- [Total variation tends to zero for the specified word](../../integrations/prove2me/missions/feray-conjugate-power-mixing/goal.lean) · [Lean port](../../integrations/mission-proofs/live/feray-conjugate-power-mixing.lean) · [@vincentmele](https://prove2.me/submissions/057121d9-8835-40da-ba75-2e3f62b23180) · 2026-12-21. Port of [the Lean proof at 6b40ecec](https://github.com/1337isnot1337/solved-conjectures/commit/6b40ececdb62f3c5c2d31b5daab39d56165ec535).

For the Prove2Me goal, @vincentmele adapted the proof to Lean 4.33.1 and showed that the platform and repository definitions of total variation agree by reflexivity. The submitted theorem `solution` then applies `total_variation_mixing` for the word στσ²τ².

**Supporting statements**

- [Conjecture 1 — The normalized marked cycle converges to uniform](../../integrations/prove2me/missions/feray-conjugate-power-mixing/marked-cycle-uniform.lean) · [@vincentmele](https://prove2.me/submissions/81633f98-c258-44c7-8cf1-1aa18444162a) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/feray-conjugate-power-mixing/marked-cycle-uniform.lean)

  For independent uniform σ and τ in Sₙ, the length of the cycle of στσ²τ² containing the marked letter, divided by n, converges in distribution to the uniform law on [0, 1]. Cinna Davis wrote the argument and the first Lean lemmas. Wade Davis (@WadeDavis) completed the formalization with OpenAI Codex. @vincentmele ported the 74 modules to Lean 4.33.1 and identified the two distribution functions by reflexivity. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FerayWordConclusions.lean#L55-L57)

- [Conjecture 2 — Ranked normalized cycles converge to PD(1)](../../integrations/prove2me/missions/feray-conjugate-power-mixing/ranked-cycles-poisson-dirichlet.lean) · [@vincentmele](https://prove2.me/submissions/26cd63c9-432f-470a-b21e-da08d296c00b) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/feray-conjugate-power-mixing/ranked-cycles-poisson-dirichlet.lean)

  For independent uniform σ and τ in Sₙ, the ranked cycle lengths of στσ²τ² divided by n converge in distribution to Poisson–Dirichlet with parameter one, tested against every bounded continuous function on real sequences. Cinna Davis wrote the argument and the first Lean lemmas. Wade Davis (@WadeDavis) completed the formalization with OpenAI Codex. @vincentmele ported the 74 modules to Lean 4.33.1 and applied the ranked-cycle theorem directly. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FerayWordConclusions.lean#L59-L62)

- [Sharp leading term with an order n⁻² error](../../integrations/prove2me/missions/feray-conjugate-power-mixing/mixing-rate.lean) · [@vincentmele](https://prove2.me/submissions/bc2c3756-df4d-4d7e-bf59-d1de4e6190a7) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/feray-conjugate-power-mixing/mixing-rate.lean)

  For independent uniform σ and τ in Sₙ, the total variation distance from the law of στσ²τ² to uniform is e⁻¹/(n − 1) + O(n⁻²). Cinna Davis wrote the argument and the first Lean lemmas. Wade Davis (@WadeDavis) completed the formalization with OpenAI Codex. @vincentmele ported the 74 modules to Lean 4.33.1 and identified the two definitions of total variation by reflexivity. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FerayWordConclusions.lean#L47-L50)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
