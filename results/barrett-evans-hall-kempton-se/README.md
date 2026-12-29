# Barrett–Evans–Hall–Kempton’s spectrally extreme graph conjecture

**Lean status:** complete. The sharp complementary algebraic connectivity bound holds for all symmetric edge weights in the unit interval on at least five vertices, with the stated equality characterization when both connectivities are below one. [Prove2Me](https://prove2.me/submissions/600cf85c-e9b7-4088-a21c-baa440d8f758).

**Status: proved.** For every weighted graph on at least five vertices, with edge weights between zero and one, let $`x`$ and $`y`$ be the algebraic connectivities of the graph and its weighted complement. Then $`x+y-2xy/n\ge1`$. When both connectivities are less than one, equality holds exactly for the authors’ $`SE(s)`$ graphs.

**Which conjecture?** The result here is [Conjecture 6](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/barrett-evans-hall-kempton-se/AUDIT.md) of Barrett, Evans, Hall and Kempton. [Scott Brown’s Lean result](https://data.palomar-registry.org/entries/PALOMAR-2026-12-24-000023-v1.json) concerns their Conjecture 1, a lower bound on the connectivity of a simple graph in terms of the number of vertices of eccentricity at least three.

[Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P007736/v/1/paper.pdf#page=3) gives Conjecture 1, including the case of an odd number of vertices of eccentricity at least three. [Theorem 2](https://worldresearchstate.com/research/papers/WRS-P007736/v/1/paper.pdf#page=5) addresses a prescribed count $`2\le m\le n-2`$. Neither statement is the minimum over complementary diameter-three pairs in Conjecture 2. The [12 December registration](https://api.datacite.org/dois/10.5281/zenodo.25123329) concerns unweighted graphs. The result here is weighted.

**Earlier work.** [David Martin Venti’s July paper](https://doi.org/10.5281/zenodo.21350056) deduces the unweighted inequality from Conjecture 1 and proves equality along a family of one-edge interpolations. [Version 3, Theorem 14.1 and Corollary 14.2](https://zenodo.org/records/21670564/files/paper_bk_v3.pdf#page=14) covers the case in which either connectivity is zero or at least one. The result here also treats $`0\lt x,y\lt1`$ and gives the stated equality classification.

The proof reduces arbitrary real weights to endpoints of a one-edge interpolation. It uses an analytic estimate for all orders at least 36 and reproducible integer certificates below that threshold. This is a computer-assisted proof of the full conjecture, not a finite-order confirmation. There is no external referee report.

[Proof](PROOF.md) · [Audit and reproduction](AUDIT.md) · [Original conjecture](https://arxiv.org/pdf/2201.04225#page=24) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/954)

## External Lean proof of the mission goal

[Weighted connectivity bound for at least five vertices and equality when both connectivities are below one](../../integrations/prove2me/missions/weighted-complement-connectivity/goal.lean) · [Lean proof](../../integrations/mission-proofs/weighted_sharp_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Sharp weighted inequality and classification below one](../../integrations/prove2me/missions/weighted-complement-connectivity/goal.lean) · [@vincentmele](https://prove2.me/submissions/600cf85c-e9b7-4088-a21c-baa440d8f758) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/weighted-complement-connectivity.lean)

  For symmetric edge weights in [0,1] on n ≥ 5 vertices, the complementary algebraic connectivities satisfy x + y − 2xy/n ≥ 1, with equality for x,y < 1 exactly for the spectrally extreme graphs. OpenAI Codex and Cinna Davis proved the conjecture of Barrett, Evans, Hall and Kempton. @vincentmele added a submission wrapper to Jaaaayden’s Lean proof written with Claude Opus 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7db2b1c7dffd510737e2a6d4b198e8c6266adc78/integrations/mission-proofs/weighted_sharp_bound.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
