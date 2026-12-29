# Builder–Blocker general position complexity conjecture

**Lean status:** partial. Both starting orders are PSPACE-complete on graphs of diameter two. The Lean languages impose the diameter condition, so membership for arbitrary graphs is still a written argument. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-231).

**Proved.** The decision problems for both starting orders in the Builder–Blocker general position game are PSPACE-complete, even on graphs of diameter two.

**Endpoint questions.** [Zixuan He, Section 5](https://worldresearchstate.com/research/papers/WRS-P012752/v/1/paper.pdf#page=8) reports PSPACE-completeness on connected diameter-two graphs for each test of equality with the static minimum or maximum, with either player starting. Those four questions compare the score to graph invariants. The reduction here asks whether the score meets a supplied threshold.

This resolves both parts of [Klavžar, Tian and Tuite, Conjecture 11](https://doi.org/10.22049/cco.2024.29122.1854). In the Builder-start game, a large universal clique forces the maximizing player's opening; in the Blocker-start game, a large set of leaves forces the minimizing player's opening. Once the universal vertex is played, the remaining choices simulate the optimization version of Node Kayles.

[Proof](PROOF.md) · [Audit and priority search](AUDIT.md) · [Exact minimax checker](verify.py) · [Tracking issue #916](https://github.com/1337isnot1337/solved-conjectures/issues/916)

**Verification:** Complete written proof and an exact minimax regression. There is no external referee report.

## External Lean proof of the mission goal

[PSPACE-completeness when Builder starts and when Blocker starts](../../integrations/prove2me/missions/builder-blocker-general-position-complexity/goal.lean) · [Lean proof](../../integrations/mission-proofs/both_starters.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6 and Claude Opus 5.5. This covers PSPACE-completeness in the standard sense, for Turing machines with polynomial space and polynomial-time many-one reductions from every PSPACE language, for both starting players. The inputs are graphs of diameter two with the threshold in unary, so hardness holds even for these graphs. Membership for graphs of larger diameter and the exact game values in the written proof are not part of the statement. The Lean proof uses the same two host graphs, but it proves the hardness of the game played inside them instead of citing it. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
