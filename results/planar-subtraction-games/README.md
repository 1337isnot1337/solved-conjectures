# The Larsson–Saha–Yokoo and Gurvich–Vyalyi planar subtraction conjectures

A player faces two heaps and fifteen allowed subtractions. On one positive rational line through the board, the winning positions are exactly those whose height is one less than a power of two. This resolves two questions about normal-play games with a fixed finite set of moves. It proves Larsson–Saha–Yokoo’s existence conjecture for a nonperiodic line and disproves Gurvich–Vyalyi’s conjecture that nonnegative subtractions always give semilinear losing sets. The same game has nonsemilinear winning sets as well. [Proof](PROOF.md) · [Original periodicity question](https://arxiv.org/html/2307.12458v4) · [Original semilinearity conjecture](https://doi.org/10.3390/a14030071)

[NHLOCAL](https://github.com/NHLOCAL) contributed the construction and proof with assistance from OpenAI ChatGPT (GPT-6.2). The repository wrote an independent exposition and checker and recorded a separate mathematical review. The contributor’s archive reports a successful Lean 4.19 verification. The repository has verified the written proof and finite arithmetic. [Contributor’s submission](https://github.com/1337isnot1337/solved-conjectures/issues/997) · [Source audit and formalization provenance](AUDIT.md) · [Independent review](REVIEW.md) · [Executable checks](check_planar_game.py) · [Focused tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1027)

**Lean status:** full. All 15 moves are distinct and valid. The ray has the exact power-of-two pattern, has no eventual period, and neither outcome class is semilinear. [Lean source](../../lean/Conjectures/NHLocalPlanar.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#nhlocalplanar)

## Prove2Me submissions

- [Binomial parity at every point of the main residue](../../integrations/prove2me/missions/planar-subtraction-games/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_f3/hex_7a/Sol_Prove2MePlanarSubtraction_exact_slice.lean) · [@mrfancypants](https://prove2.me/submissions/9fd4b06a-f4be-44fa-8a28-a86ab1c717eb) · 2026-12-15

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
