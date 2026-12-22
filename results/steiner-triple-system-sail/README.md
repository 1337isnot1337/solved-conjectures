# The Steiner triple system sail problem

**Lean status:** full. Lean proves the uniform count, existence from order 84, the limiting lower density of 1/49, the one-color disjoint packing with limiting lower rate 1/4802, and the fixed disjoint-union Ramsey consequence. [Theorems and verification receipt](FORMALIZATION.md).

Every red–blue coloring of the blocks of a Steiner triple system of order at least 84 contains a monochromatic sail. A sail has three blocks through a center and one block meeting all three away from the center. At least $1/49-o(1)$ of all sails have one color, and one color contains linearly many pairwise vertex-disjoint sails. The result answers Gyárfás’s two-color question in arbitrary systems. [Original Ramsey question](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf) · [Gyárfás’s Question 2.8](https://real.mtak.hu/162708/1/ejc40.pdf).

[Proof](PROOF.md) · [Source and priority audit](AUDIT.md) · [Exact enumeration](verify.py) · [Independent review](https://github.com/1337isnot1337/solved-conjectures/issues/813#issuecomment-7191264504) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/813)

If you use this theorem, please credit the authors of the work you use and cite both [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/steiner-triple-system-sail/PROOF.md). Cite [Granath, Gyárfás, Hardee, Watson and Wu](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf) and [Gyárfás’s survey](https://real.mtak.hu/162708/1/ejc40.pdf) for the original problem.

## Prove2Me submissions

- [Quantitative all-orders monochromatic sail bound](../../integrations/prove2me/missions/steiner-triple-system-sail/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_4c/hex_19/Sol_Prove2MeSteinerSailSupersaturation_monochromatic_sail_bound.lean) · [@ichxorya](https://prove2.me/submissions/53d4c4fd-5c2d-4725-8b0b-34243002ba12) · 2026-12-16

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
