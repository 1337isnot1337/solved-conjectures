# Ferroni–Pagaria–Vecchi’s type B real-rootedness conjecture

**Proved.** For every rank, all roots of the type B Poincaré polynomial are real, negative and simple. Consecutive ranks strictly interlace. This is Conjecture 4.13 of Ferroni, Pagaria and Vecchi, not the earlier type A conjecture.

**External Lean proof.** [@Louis’s accepted Lean proof](https://prove2.me/submissions/625ebfdd-3f41-4b87-89da-3a813a6ff723) covers Conjecture 4.13, simplicity, negativity and strict interlacing at every positive rank. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

- [Complete proof](PROOF.md)
- [Source, scope and audit](AUDIT.md)
- [Exact-algebra check](verify.py)
- [Research issue #776](https://github.com/1337isnot1337/solved-conjectures/issues/776)

The written proof is all-rank and does not depend on the computational check. The external proof is tracked separately from the shared Lean package.
