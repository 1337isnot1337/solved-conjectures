# Athanasiadis–Chapoton’s polar preorder duality conjecture

**Related work.** Alongside [Luo’s preprint](https://arxiv.org/abs/2609.28507), see [Principia Math In Progress, Problem 374964](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-374964/mathdb-374964-solution.tex#L65-L80). Its treatment of ordinal sums in Conjecture 6.3 uses the same explicit gauge. The reversal statement in Conjecture 6.2 is distinct.

**Proved.** A lattice-preserving transfer gives the same Ehrhart series for opposite polar preorder polytopes, with convex mutations and a finite numerator model.

- [Lean formalization](FORMALIZATION.md)
- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #423](https://github.com/1337isnot1337/solved-conjectures/issues/423)

**Lean status:** full for Conjecture 6.2. Lean proves Conjecture 6.2 for every finite preorder. The actual polar dilates have equivalent lattice-point sets, hence equal Ehrhart series and numerators. The real transfer is a positively homogeneous homeomorphism.

## Prove2Me submissions

- [Equinumerosity of lattice points in all integral dilations](../../integrations/prove2me/missions/athanasiadis-chapoton-polar-duality/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_cf/hex_2c/Sol_Prove2MeAthanasiadisChapotonPolar_all_dilations.lean) · [@N3thunt3r69](https://prove2.me/submissions/0875d80a-5ec7-417b-b76f-36a907e92647) · 2026-12-18. Credits the written proof for the gauge and transfer coordinates.

**Supporting statements**

- [A lattice-preserving homogeneous homeomorphism](../../integrations/prove2me/missions/athanasiadis-chapoton-polar-duality/geometric-transfer.lean) · [@vincentmele](https://prove2.me/submissions/e5561ff8-c30c-47c2-b44d-91f6b3369eaf) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/athanasiadis-chapoton-polar-duality/geometric-transfer.lean)

  For every finite preorder, a positively homogeneous homeomorphism of the ambient real coordinate space carries its polar polytope onto the polar of the reverse preorder and maps the integer lattice onto itself. OpenAI Codex and Cinna Davis used Luo’s gauge and Stanley’s transfer. @AlexisFimeyer formalized the argument in Lean. @vincentmele ported the four modules and proved the two definitions of the polar agree. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/AthanasiadisChapotonPolar.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
