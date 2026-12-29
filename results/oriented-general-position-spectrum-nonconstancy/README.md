# Oriented general position spectrum nonconstancy conjecture

**Proved.** Every connected finite graph on at least three vertices admits two orientations with different directed general position numbers. In fact, among all finite graphs, exactly the disjoint unions of edges and isolated vertices have a singleton spectrum.

**Lean status:** full. All orientations of a finite simple graph have the same general position number exactly when every vertex has at most one neighbor. This includes the connected case. [Lean source](../../lean/Conjectures/OrientedGPSpectrum.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#orientedgpspectrum)

This settles [Conjecture 4.3 of Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite](https://arxiv.org/html/2604.15909v1#S4.SS1). A greedy path partition yields a low orientation and an induced endpoint set that can be enlarged by one vertex in a high orientation. The proof does not decide whether intermediate values are attained.

[Proof](PROOF.md) · [Audit and literature search](AUDIT.md) · [Executable check](verify.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/903)

**Verification:** Complete written proof, with a separate argument audit and exhaustive finite regression. No external refereeing.

**Restricted orientations.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P011258/v/1/paper.pdf#page=1) cites this proof for unrestricted orientations. [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P011258/v/1/paper.pdf#page=3) studies constancy within strong orientations and within orientations without sources or sinks. Variation over all orientations alone does not imply variation under either restriction.

## Prove2Me submissions

- [Orientation-independent general position exactly at maximum degree at most one](../../integrations/prove2me/missions/oriented-general-position-spectrum-nonconstancy/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_94/hex_eb/Sol_Prove2MeOrientedGPSpectrum_singleton_iff_max_degree_one.lean) · [@ichxorya](https://prove2.me/submissions/69df0f32-a1c4-406d-b20a-377a2d2cca60) · 2026-12-16

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
