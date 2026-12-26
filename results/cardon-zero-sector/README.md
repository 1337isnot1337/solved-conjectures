# Cardon–Forgács–Piotrowski–Sorensen–White conjecture

Negative answer to Question 6.1. For every real p>2 there are positive α arbitrarily close to zero for which the proposed diagonal operator fails even to preserve real-rootedness. An exact cubic certificate refutes the universally quantified sufficiency; the remaining parameter classification is separate.

- [Complete proof](PROOF.md)
- [Publication audit](AUDIT.md)
- [Exact rational verifier](verify.py)
- [Discovery and review thread](https://github.com/1337isnot1337/solved-conjectures/issues/136)

Lean verifies the exact disproof and, for every real p > 2, failure throughout a small positive-damping interval. The proof passed internal review. Attribution and prior-art limitations are preserved in the proof and audit.

- [Lean formalization and precise scope](LEAN.md)

## Prove2Me submissions

- [The proposed universal threshold characterization is false](../../integrations/prove2me/missions/cardon-zero-sector/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_73/hex_eb/Sol_Prove2MeZeroSector_question_false.lean) · [@N3thunt3r69](https://prove2.me/submissions/87a49130-4be7-49cb-8d3e-9be71199013c) · 2026-12-18. @N3thunt3r69 formalized the repository’s triple-root test using the rational parameter 99/100. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/cardon-zero-sector/PROOF.md)

**Supporting statements**

- [Explicit failure at exponent three](../../integrations/prove2me/missions/cardon-zero-sector/cubic-witness.lean) · [@vincentmele](https://prove2.me/submissions/cda47c76-6bd8-4bc9-98de-19ff4a1b18b3) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/cardon-zero-sector/cubic-witness.lean)

  For p = 3 and α = log(16/15)/6 the diagonal operator with multipliers exp(−αk³) fails to reduce zero sectors, disproving the proposed characterization in Question 6.1. OpenAI Codex and Cinna Davis gave the cubic counterexample and its Lean proof. @vincentmele ported the file and applied the original theorem directly to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/CardonZeroSector.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
