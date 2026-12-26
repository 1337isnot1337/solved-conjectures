# Xu–Zhou’s diameter–Laplacian conjecture

**Proved.** Proves the complete parameterized bound for the high Laplacian spectrum of a graph of given diameter, including the closed endpoint. A separated doubled-layer family attains the bound for arbitrarily large parameters.

- [Complete proof and sharp family](PROOF.md)
- [Independent proof and priority audit](AUDIT.md)
- [Earlier work and search scope](PRIORITY.md)
- [Exact rational inertia checker](check.py)
- [Discovery issue #487](https://github.com/1337isnot1337/solved-conjectures/issues/487)

[Lean verifies Conjecture 1.1](FORMALIZATION.md) for all admissible parameters and the literal closed interval. Lean also verifies attainment for every positive number of doubled layers, with unbounded parameter `c`.

## Prove2Me submissions

- [All admissible orders, diameters, and parameters](../../integrations/prove2me/missions/xu-zhou-laplacian-diameter/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_6e/hex_23/Sol_Prove2MeLaplacianDiameter_spectral_count.lean) · [@ichxorya](https://prove2.me/submissions/8e1864a3-a30d-4b99-9352-2d29e519fb5e) · 2026-12-17. Reuses Lean code from this repository. @ichxorya ported the repository’s Xu–Zhou Lean formalization, added four compatibility lemmas and supplied the XuZhouBridge translation. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/XuZhouDiameter.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
