# Cameron–Clow’s 2K₂-free path-perfect conjecture

**Status:** Disproved.

**Lean status:** full. Arbitrarily large vertex-critical graphs free of induced 2K₂ and P₅ have chromatic number one above their path span. This refutes both path-perfectness claims. The separate fixed-chromatic-number construction is outside this check. [Lean source](../../lean/Conjectures/TwoKTwoPathPerfect.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#twoktwopathperfect)

Cameron and Clow conjectured that excluding an induced pair of
disjoint edges forces a graph to be path-perfect. The proof gives
infinitely many vertex-critical counterexamples. In each, the
whole graph needs one more color than the vertices of any path.

The same graphs refute the stronger $P_5$-free conjecture and
show that five is the least forbidden induced-path order for
which path-perfectness can fail.

- [Proof](PROOF.md)
- [Literature audit](SOURCES.md)
- [Independent review](REVIEW.md)
- [Fixed-chromatic-number family from prior selector gadgets](SELECTORS.md)
- [Finite checks](verify.py)

## Prove2Me submissions

- [Unbounded-order counterexamples with both forbidden induced graphs](../../integrations/prove2me/missions/cameron-clow-twok2-free-path-perfect/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_2c/hex_c4/Sol_Prove2MeTwoKTwoPathPerfect_counterfamily.lean) · [@ichxorya](https://prove2.me/submissions/aab0b1ce-c8e3-4b01-9635-66bc4c7040d7) · 2026-12-16

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
