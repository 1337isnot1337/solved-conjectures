# Ferroni–Pagaria–Vecchi’s type B real-rootedness conjecture

**Proved.** For every rank, all roots of the type B Poincaré polynomial are real, negative and simple. Consecutive ranks strictly interlace. This is Conjecture 4.13 of Ferroni, Pagaria and Vecchi, not the earlier type A conjecture.

**Lean status:** full. At every positive rank the type B polynomials have the prescribed number of simple negative roots, with strict interlacing between consecutive ranks. [Lean source](../../lean/Conjectures/TypeBInterlacing.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#typebinterlacing)

**Related proof.** [Logan Eberwein’s Theorem 1.1](https://github.com/loganeberwein/open-problems/blob/31efdf8af39018e98768f5d80033c26f87396b81/type-b-moduli/README.md) gives the same simple negative roots and strict interlacing. His Theorem 1.2 gives ultra-log-concavity. His Lean statements use the recursion, with the geometric identification supplied by Ferroni, Pagaria and Vecchi. The [24 December addition to his repository](https://github.com/loganeberwein/open-problems/commit/872c4de0d9190d860f24d4db723abaf026795016) follows [our 26 November proof](https://github.com/1337isnot1337/solved-conjectures/commit/88df95102487e8cfdef99a148fafb5c48e866d03).

**External Lean proof.** [@Louis’s accepted Lean proof](https://prove2.me/submissions/625ebfdd-3f41-4b87-89da-3a813a6ff723) covers Conjecture 4.13, simplicity, negativity and strict interlacing at every positive rank. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

- [Complete proof](PROOF.md)
- [Source, scope and audit](AUDIT.md)
- [Exact-algebra check](verify.py)
- [Research issue #776](https://github.com/1337isnot1337/solved-conjectures/issues/776)

The written proof is all-rank and does not depend on the computational check.

## Prove2Me submissions

- [Negative simple roots and strict consecutive-rank interlacing](../../integrations/prove2me/missions/ferroni-pagaria-vecchi-type-b/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_79/hex_ec/Sol_Prove2MeTypeB_negative_simple_roots.lean) · [@Louis](https://prove2.me/submissions/625ebfdd-3f41-4b87-89da-3a813a6ff723) · 2026-12-02

The proof covers all positive ranks, including simple negative roots and strict interlacing.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
