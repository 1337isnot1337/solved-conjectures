# Dall’Ara–Dumitrescu’s higher-dimensional cube covering question

For every dimension $`d\ge3`$, a finite collection of axis-parallel cubes of different sizes can force every disjoint subfamily to cover strictly less than $`2^{-d}`$ of its union. More precisely,

```math
F(Q^d)\le 2^{-d}-\frac{1}{1088}\left(\frac{2}{7}\right)^{d-2}.
```

Cinna Davis constructs the higher-dimensional examples from Ajtai’s planar arrangement. Ajtai anticipated the qualitative conclusion in 1973. The explicit argument answers §7.2(6) in the survey and leaves the exact optimal fraction open. [Primary question](https://arxiv.org/pdf/2604.17509v3#page=14) · [Historical attribution](https://adriandumitrescu.org/rado.pdf#page=20)

**Verification.** Independently reviewed written proof with two exact Python checks. No external referee report is recorded. [Proof](PROOF.md) · [Independent review and replay instructions](REVIEW.md) · [Planar verifier](verify-planar-gadget.py) · [Cube bound verifier](verify_lift.py)

**Lean status:** complete. [`DallaraDumitrescuCubeCovering.lean`](../../lean/Conjectures/DallaraDumitrescuCubeCovering.lean) proves the bound for every $`d\ge3`$, using only the standard axioms. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [An explicit deficit below the fraction two to the negative dimension](../../integrations/prove2me/missions/dallara-dumitrescu-cube-covering/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_ab/hex_fc/Sol_Prove2MeCubeCovering_strict_cube_covering.lean) · [@N3thunt3r69](https://prove2.me/submissions/e2fc8efd-107a-4244-8ff4-f1001d0f8453) · 2026-12-18. @N3thunt3r69 adapted Cinna Davis’s grid and even-integer slice argument, changing the central squares from side 14 to side 12 to obtain a finite witness at the stated bound. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/dallara-dumitrescu-cube-covering/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
