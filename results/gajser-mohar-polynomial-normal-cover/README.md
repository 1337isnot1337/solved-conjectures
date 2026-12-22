# Gajser–Mohar’s polynomial normal-cover conjecture

**Proved.** The extremal order of a graph with a normal cover by
cliques of size at most $`c`$ and stable sets of size at most $`s`$
grows as $`\Theta_c(s^c)`$ for every fixed positive integer $`c`$.

**Lean status:** full. The finite upper and matching lower growth bounds give the sharp polynomial degree for normal graph covers with fixed clique bound. [Lean source](../../lean/Conjectures/NormalGraphCoverOrder.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#normalgraphcoverorder)

This resolves the polynomial question at the end of §4 of Gajser
and Mohar's paper, including the optimal exponent. It does not
determine their two-parameter extremal function or sharp constants.

- [Proof and bounds](PROOF.md)
- [Source and novelty audit](SOURCES.md)
- [Independent mathematical review](REVIEW.md)
- [Finite checks](verify.py)
- [Discovery and review issue #989](https://github.com/1337isnot1337/solved-conjectures/issues/989)

This is a written proof with finite regression
checks on its constructions.

## Prove2Me submissions

- [Order upper bound and matching growth degree](../../integrations/prove2me/missions/gajser-mohar-polynomial-normal-cover/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_b2/hex_b4/Sol_Prove2MeNormalGraphCoverOrder_sharp_polynomial_degree.lean) · [@ichxorya](https://prove2.me/submissions/5fd56c2f-8ba4-4d86-a19a-d40e33ba8450) · 2026-12-16

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
