# Cameron–Clow’s co-diamond path-perfect conjecture

Every co-diamond-free graph is path-perfect. Every induced
subgraph has a path whose vertex span preserves its full
chromatic number. Color criticality forces enough connectivity
to apply the Chvátal–Erdős theorem. An alternative proof uses
a matching of connector labels to gaps between paths.

**Lean status:** full. Every induced subgraph of a finite co-diamond-free graph has path span equal to its chromatic number. The Hamiltonian strengthening remains written. [Lean source](../../lean/Conjectures/CoDiamondPathPerfect.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#codiamondpathperfect)

This is the entire co-diamond-free assertion raised by
Cameron and Clow. It does not settle their separate
two-disjoint-edges assertion or the unrestricted
Erdős–Hajnal odd-cycle problem.

- [Written proof](PROOF.md)
- [Constructive Hall proof](HALL-CONSTRUCTION.md)
- [Hamiltonian strengthening](HAMILTONIAN.md)
- [Independent review](REVIEW.md)
- [Primary sources and prior-work audit](SOURCES.md)
- [Reproducible finite checks](verify.py)
- [Connectivity and Hamilton-cycle checks](verify_hamiltonian.py)
- [Tracking issue #1002](https://github.com/1337isnot1337/solved-conjectures/issues/1002)

## Prove2Me submissions

- [Exact co-diamond-free path-perfect assertion](../../integrations/prove2me/missions/cameron-clow-co-diamond-path-perfect/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_f8/hex_67/Sol_Prove2MeCoDiamondPathPerfect_co_diamond_path_perfect.lean) · [@N3thunt3r69](https://prove2.me/submissions/f3526cf6-e6bc-45a4-b8b1-6b39abfd45ee) · 2026-12-18. @N3thunt3r69 adapted the repository’s critical-subgraph reduction and coloring witness, replacing the connectivity and Hall arguments with a longest-path successor injection. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cameron-clow-co-diamond-path-perfect/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
