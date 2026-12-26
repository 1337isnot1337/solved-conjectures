# Misère Domination Game

**Status:** proved for every path and cycle, answering the first clause of Brito–Marcilon–Martins–Sampaio's Question 2. The separate arbitrary-tree clause remains open. Lean-formalized for every path and cycle: see the [formalization scope](FORMALIZATION.md).

On a path the second player wins exactly at orders 1 and 5 and at all orders congruent to 2 modulo 4. On a cycle the first player wins exactly at orders 4 and 8 and at all orders at least 13 congruent to 1 modulo 4.

The proof gives a linear-scan formula for the entire impartial misère octal game 0.337, including arbitrary heap sums. This also disproves the proposed algebraic periodicity in Liang's sense for 0.337, for every parameter tuple.

[Proof](PROOF.md) · [Periodicity](PERIODICITY.md) · [Audit](AUDIT.md) · [Solver](solve.py) · [Checker](verify.py)

Follow-up: [exact misère quotient](EXACT-QUOTIENT.md) · [sums of even cycles](EVEN-CYCLE-SUMS.md) · [mixed cycle sums and the obstruction for longer odd cycles](MIXED-CYCLE-SUMS.md).

## Prove2Me submissions

- [The second-player path outcome](../../integrations/prove2me/missions/misere-domination-game/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_92/hex_90/Sol_Prove2MeMisereDominationGame_path_outcome.lean) · [@N3thunt3r69](https://prove2.me/submissions/100d2173-c66f-4e75-a9ff-b5f5313f074b) · 2026-12-18

**Supporting statements**

- [The first-player cycle outcome](../../integrations/prove2me/missions/misere-domination-game/cycle-outcome.lean) · [@vincentmele](https://prove2.me/submissions/69332649-bb65-46e6-93b8-9a304b4a4b4e) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/misere-domination-game/cycle-outcome.lean)

  In the misère domination game starting with no dominated vertices on a cycle of order n ≥ 3, the first player wins exactly when n is 4 or 8, or n ≥ 13 and n is 1 modulo 4. OpenAI Codex and Cinna Davis supplied the written result answering the cycle clause of Brito, Marcilon, Martins and Sampaio’s Question 2. Claude and Claude Opus 5.5 supplied the original Lean formalization. @vincentmele ported ten modules and connected the dominated-set game and cycle adjacency to the repository definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/87688d76ebf33ba230deeafa8865092053bd6bc0/lean/Conjectures/MisereDominationGame.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
