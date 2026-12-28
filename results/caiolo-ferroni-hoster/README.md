# Caiolo–Ferroni–Hoster conjecture

Disproof of [Conjecture 7.3](https://arxiv.org/html/2605.28474v1#S7.SS2) and its accompanying augmented real-rootedness assertion. For every prime power q ≥ 17, a simple rank-five matroid constructed by hyperplane coalescence has a dual Chow polynomial with no real roots and a dual right augmented polynomial with exactly one real root, at -1. The proof credits Bérczi–Coron–Eur–Li's original construction method and applies the dual gamma identity of Caiolo–Ferroni–Hoster.

**External Lean proof.** [unbowedgod’s Lean disproof](https://github.com/lefttosolve2/open-math-agents/blob/d8f429c8914ceb7073e941ab6688fb1620932456/proofs/arxiv-2609.13417.lean#L4-L16) explicitly adapts this collection’s formal matroid construction and credits Davis for the rank-five witness at 17. It settles the universal question in the [first-index supplement](FIRST-INDEX.md). The full prime-power family and asymptotic remain separate. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md). [Statement](../../integrations/mission-proofs/open-math-agents/OMAStatements/S_arxiv_2609_13417.lean) · [Lean proof](../../integrations/mission-proofs/open-math-agents/OMAProofs/P_arxiv_2609_13417.lean) · [Sources and checks](../../integrations/mission-proofs/OTHER-SOURCES.md#open-math-agents)

**Later work on the construction.** [Robert Stefanowicz, Theorem 1.1](https://zenodo.org/records/24573345/files/Lieb-Stefanowicz-Root-Order-Thresholds-v2.1.pdf#page=2) varies the number of retained labels in the rank-five example while keeping every block on those labels. In one range both dual polynomials have only simple negative roots, yet their roots fail even to interlace weakly. This separates the loss of interlacing from the loss of real-rootedness.

- [Complete proof](PROOF.md)
- [Lean theorem](../../lean/Conjectures/CaioloFerroniHoster.lean)
- [Lean review and replay](LEAN_REVIEW.md)
- [Exact verifier](verify_counterexample.py)
- [Exact rank threshold (supplement)](RANKS.md), with [Lean theorem](../../lean/Conjectures/CaioloFerroniHosterRanks.lean) and [exact checks](verify_ranks.py). It also records silverdolphin863's later [rank-four interlacing counterexample](RANKS.md#rank-four-interlacing-counterexample), checked by a repository agent; no independent human review.
- [Strict rank-four interlacing for special classes (supplement)](RANK-FOUR.md), with [exact checks](verify_rank_four.py). By Sri Nesan ([@snesan821](https://github.com/snesan821)), developed with OpenAI ChatGPT (Atlas), from [issue #675](https://github.com/1337isnot1337/solved-conjectures/issues/675). It covers matroids with a fixed line whose off-pencil planes have small line excess, planes of at most 11 points (including all binary matroids), ternary matroids and hyperplanes missing exactly two points. Reviewed by a repository agent; no independent human review and no Lean verification.
- [First-index counterexample for the ordinary inverse Kazhdan–Lusztig polynomial](FIRST-INDEX.md). This family answers Badalov’s remaining boundary question, with first Turán ratio asymptotic to 18/q. The supplement has [independent written review and exact checks](FIRST-INDEX-REVIEW.md), with no Lean verification.
- [Internal mathematical and source audit](AUDIT.md)
- [Discovery and attribution: issue #111](https://github.com/1337isnot1337/solved-conjectures/issues/111)

Run `python3 verify_counterexample.py` with SymPy 1.14.0 installed. Both exact recursions and the symbolic sign certificate passed. Lean verifies the full family, including the matroid and its two dual polynomials. The result passed internal review. No priority is claimed. The two related assertions count as one result. The supplement proves that dual Chow real-rootedness holds for all matroids of rank r exactly when r ≤ 4. With the later rank-four counterexample, interlacing holds exactly when r ≤ 3.

## Prove2Me submissions

- [Counterexample family for both dual Chow real-rootedness assertions](../../integrations/prove2me/missions/caiolo-ferroni-hoster/goal.lean) · [Lean port](../../integrations/mission-proofs/live/caiolo-ferroni-hoster.lean) · [@vincentmele](https://prove2.me/submissions/7edf775d-baec-4221-b970-38526ca2156e) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/CaioloFerroniHoster.lean). The construction method is due to Bérczi, Coron, Eur and Li.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
