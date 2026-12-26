# Cioba–Savvas shutout number conjecture

**Proved.** For every positive integer $s$, the maximum degree of a graph on which Maker can force a free $s$-star is at least $2^s/8$. In fact for $s\ge3$, Breaker prevents even an immediate $s$-shutout on every graph of maximum degree at most $2^{s-3}$.

This proves the intended exponential bound in [Conjecture 3.2 of Cioba–Savvas](https://michailsavvas.github.io/documents/Shutout.pdf), and therefore its weaker Conjecture 3.3. Breaker chooses which endpoint of Maker's edge to mark by maintaining one local linear test at the endpoints. The separate numerical Conjecture 3.4 is outside this result.

[Proof](PROOF.md) · [Audit and priority search](AUDIT.md) · [Exact regression](verify.py) · [Lean formalization](FORMALIZATION.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/cioba-savvas-shutout-number/verification/receipt.json) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/905)

**Verification.** The four-module Lean proof checks the universal degree inequality and the extended-natural infimum bounds. The finite-valued formulation uses the published existence of a winning graph. The identification of local and global shutout numbers also uses the source paper. The scoped strict build, axiom audit, and kernel replay passed. [Lean scope](FORMALIZATION.md)

## Prove2Me submissions

- [The full explicit degree condition for Breaker](../../integrations/prove2me/missions/cioba-savvas-shutout-number/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_de/hex_35/Sol_Prove2MeShutoutBreakerStrategy_degree_condition.lean) · [@ichxorya](https://prove2.me/submissions/1d0c5d9c-c499-48ba-aa8f-07b021e97c2d) · 2026-12-17. Reuses Lean code from this repository. Cinna Davis contributed the written result. Carlos Roberto Martim Junior (@carlosmartimjunior) formalized it in Lean. @ichxorya ported the four modules and added ShutoutBridge. [Source](https://github.com/1337isnot1337/solved-conjectures/commit/9a2573b014fcfba8c4b763d70c7a4f8e352b3eb7)

**Supporting statements**

- [Every winning Maker host needs the stated exponential degree](../../integrations/prove2me/missions/cioba-savvas-shutout-number/exponential-degree-bound.lean) · [@ichxorya](https://prove2.me/submissions/a5f97353-17e2-4027-83cc-babe56701e79) · 2026-12-17 · [Lean proof](../../integrations/mission-proofs/live/side/cioba-savvas-shutout-number/exponential-degree-bound.lean)

  For every positive integer s, Breaker can prevent an immediate free s-star on every finite simple graph of maximum degree strictly less than 2ˢ/8. OpenAI Codex and Cinna Davis adapted Chen–Chen–Yang’s degree-game argument. Carlos Roberto Martim Junior used Antigravity with Gemini 4 Carbon for the Lean proof and Gemini 4 Neon for review. @ichxorya ported the proof and matched the game recursions and maximum degrees. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/CiobaSavvasShutout.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
