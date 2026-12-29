# Fractional general position conjecture for square grids

**Lean status:** complete. Lean proves the corner-truncation formula for every even side length at least four and the two-candidate checkerboard formula for every odd side length at least three, covering Conjecture 5.38. [Prove2Me](https://prove2.me/submissions/a3dc1e1e-7d2d-4335-ac89-96e8619fbcb2).

**Proved.** The exact fractional general position number of every square grid is given by the conjectured lower bound: corner truncation for even side length and checkerboard truncation for odd side length. The proof gives a minimum-weight fractional geodesic cover. The two orientations are coupled through the rank graph of the grid, using a linear potential whose boundary values satisfy a closed recurrence.

**Another proof.** [Arun Saha’s 27 November manuscript](https://zenodo.org/records/24612793/files/proof_fractional_gp_square_grid.pdf#page=1) gives the same optimum for every square grid of side at least three by constructing a flow from a discrete harmonic potential. Saha’s [priority note](https://github.com/arunsahabytes/fractional-gp-grid/blob/c416bc940e0b629b017f07bfec7065fc1672e52d/README.md#L12) describes the argument as independent and cites [this project’s 26 November proof](https://github.com/1337isnot1337/solved-conjectures/pull/911).

This resolves both assertions of [Conjecture 5.38 of Ullas Chandran, Klavžar and Tuite](https://arxiv.org/html/2501.19385v5#S5.SS4). The lower constructions and the two-flow formulation are from [Fitzpatrick, Janssen and Nowakowski (2006)](https://ajc.maths.uq.edu.au/?page=get_volumes&volume=34).

[Statement and proof](PROOF.md) · [Even orders](EVEN-EXACT.md) · [Odd orders](ODD-EXACT.md) · [Audit and literature search](AUDIT.md) · [Exact checker](verify.py) · [Tracking issue #909](https://github.com/1337isnot1337/solved-conjectures/issues/909)

**Verification:** Complete written proof and an exact rational regression independent of any optimizer. There is no external referee report.

**Rectangular grids.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P011134/v/1/paper.pdf#page=1) cites this project’s parity formulas for squares. [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P011134/v/1/paper.pdf#page=2) gives an exact finite procedure on rectangles and a closed formula for sufficiently long rectangles of each fixed width.

## External Lean proof of the mission goal

[Exact values for even side lengths at least four and odd side lengths at least three](../../integrations/prove2me/missions/fractional-general-position-square-grids/goal.lean) · [Lean proof](../../integrations/mission-proofs/exact_fractional_value.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Exact square-grid value with the source parity thresholds](../../integrations/prove2me/missions/fractional-general-position-square-grids/goal.lean) · [@vincentmele](https://prove2.me/submissions/a3dc1e1e-7d2d-4335-ac89-96e8619fbcb2) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/fractional-general-position-square-grids.lean)

  Conjecture 5.38 holds for square grids of every even side length at least four by the corner-truncation formula and every odd side length at least three by the two-candidate checkerboard formula. Fitzpatrick, Janssen and Nowakowski supplied the lower bounds, and OpenAI Codex and Cinna Davis supplied the matching upper bounds. @vincentmele added a submission wrapper to Jaaaayden’s Lean proof written with Claude Opus 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7db2b1c7dffd510737e2a6d4b198e8c6266adc78/integrations/mission-proofs/exact_fractional_value.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
