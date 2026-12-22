# Cioba–Savvas shutout number conjecture

**Proved.** For every positive integer $s$, the maximum degree of a graph on which Maker can force a free $s$-star is at least $2^s/8$. In fact for $s\ge3$, Breaker prevents even an immediate $s$-shutout on every graph of maximum degree at most $2^{s-3}$.

This proves the intended exponential bound in [Conjecture 3.2 of Cioba–Savvas](https://michailsavvas.github.io/documents/Shutout.pdf), and therefore its weaker Conjecture 3.3. Breaker chooses which endpoint of Maker's edge to mark by maintaining one local linear test at the endpoints. The separate numerical Conjecture 3.4 is outside this result.

[Proof](PROOF.md) · [Audit and priority search](AUDIT.md) · [Exact regression](verify.py) · [Lean formalization](FORMALIZATION.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/cioba-savvas-shutout-number/verification/receipt.json) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/905)

**Verification.** The four-module Lean proof checks the universal degree inequality and the extended-natural infimum bounds. The finite-valued formulation uses the published existence of a winning graph. The identification of local and global shutout numbers also uses the source paper. The scoped strict build, axiom audit, and kernel replay passed. [Lean scope](FORMALIZATION.md)

## Prove2Me submissions

- [The full explicit degree condition for Breaker](../../integrations/prove2me/missions/cioba-savvas-shutout-number/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_de/hex_35/Sol_Prove2MeShutoutBreakerStrategy_degree_condition.lean) · [@ichxorya](https://prove2.me/submissions/1d0c5d9c-c499-48ba-aa8f-07b021e97c2d) · 2026-12-17. Reuses Lean code from this repository.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
