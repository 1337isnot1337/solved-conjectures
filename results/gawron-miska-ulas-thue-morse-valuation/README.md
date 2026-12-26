# Gawron–Miska–Ulas’s Thue–Morse valuation conjecture

**Disproved.** Refutes general 2-adic block constancy at exponent 17 and gives counterexamples for every k≥11.

- [Proof and stronger result](PROOF.md)
- [Complete Lean formalization](../../lean/Conjectures/ThueMorseValuation.lean) and [local verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-thue-morse-valuation-publication-20261124/receipt.json)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #429](https://github.com/1337isnot1337/solved-conjectures/issues/429)

## Prove2Me submissions

- [The exact valuations for every k≥11](../../integrations/prove2me/missions/gawron-miska-ulas-thue-morse-valuation/goal.lean) · [Lean port](../../integrations/mission-proofs/live/gawron-miska-ulas-thue-morse-valuation.lean) · [@vincentmele](https://prove2.me/submissions/6d246eef-a2f3-4b73-a934-7fc958ee251d) · 2026-12-20. @vincentmele ported the repository’s Lean proof and connected the recursive coefficient and valuation definitions to the polynomial coefficients and 2-adic valuation. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/ThueMorseValuation.lean)

**Supporting statements**

- [The exact smaller counterexample](../../integrations/prove2me/missions/gawron-miska-ulas-thue-morse-valuation/exponent-seventeen.lean) · [@ichxorya](https://prove2.me/submissions/8697aa0c-03db-41cb-a14d-416c910b8f71) · 2026-12-11 · [Lean proof](../../integrations/mission-proofs/live/side/gawron-miska-ulas-thue-morse-valuation/exponent-seventeen.lean)

  In the seventeenth power of the Thue–Morse series, the coefficients of degrees 503 and 504 have 2-adic valuations 18 and 19, disproving block constancy in Conjecture 5.2. @ichxorya verified the exponent-17 witness of OpenAI Codex and Cinna Davis in Lean by truncated convolution modulo 2²⁰. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/66d9c8fa81d004e8448e45000a02471973cc702a/results/gawron-miska-ulas-thue-morse-valuation/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
