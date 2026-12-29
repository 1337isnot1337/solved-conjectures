# CUT arithmetic periodicity with a preperiod

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

For the finite-cut-set case of Dailly et al.’s Open Problem 4, the test decides whether a supplied prefix and arithmetic tail give the game's actual Sprague–Grundy sequence. Both examples have preperiod 6, period 12 and saltus 8. The paper’s definition also permits infinite cut sets. [Open Problem 4 and the rules of CUT](https://arxiv.org/pdf/1803.02621#page=20).

**Earlier family.** [Ellis and Thanatipanonda, Theorem 3](https://arxiv.org/pdf/2203.02457v1#page=3) determine the nim-sequence for $`C=\{1,2c\}`$ with $`c\ge2`$. That formula and the decision procedure here address different questions. Our procedure checks a proposed sequence with a possible preperiod for any finite cut set, including $`\{1,2,8\}`$ and $`\{1,2,7,8\}`$.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/cut-arithmetic-periodicity/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Lean verifies the terminating test for each supplied candidate, completeness
of the finite candidate lists as their size bound increases, and both concrete
games. Searching the lists with increasing bounds halts if a valid candidate
exists. The question of whether a given game has any arithmetic tail is a
separate problem. [Exact test and search scope](GENERAL_LEAN.md).

`CutPeriod.Weight.both_games_exact` identifies the actual recursively defined
games for cuts `{1,2,8}` and `{1,2,7,8}` with the stated sequence at every pile
size, including zero. Both have least positive eventual arithmetic period 12,
saltus 8, and earliest period-12 start at pile 7, hence preperiod 6 on positive
piles. The proof uses finite quotient/residue tables, a proved collision bound,
and explicit lower-option constructions. It does not depend on the unfinished
large higher-pile automata certificates.

All seven new modules passed source checks and the ownership-based axiom audit;
all 23 modules in their exact project closure passed independent kernel replay.
See [the general Lean proof](GENERAL_LEAN.md), [the concrete proof plan](LEAN_PLAN.md),
and [the status report](../../docs/lean-status.md).

## Supporting files

- [`GENERAL_LEAN.md`](GENERAL_LEAN.md)
- [`LEAN_PLAN.md`](LEAN_PLAN.md)
- [`generate_lean_certificates.py`](generate_lean_certificates.py)
- [`generate_weight_certificates.py`](generate_weight_certificates.py)

## Prove2Me submissions

- [One exact Grundy function for both cut sets](../../integrations/prove2me/missions/cut-arithmetic-periodicity/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_23/hex_0d/Sol_Prove2MeCutArithmeticPeriodicity_both_games_exact.lean) · [@mrfancypants](https://prove2.me/submissions/87827f6a-fdaa-46f5-9ab8-6ca60511e4df) · 2026-12-15

**Supporting statements**

- [Least eventual period and earliest start](../../integrations/prove2me/missions/cut-arithmetic-periodicity/optimal-period.lean) · [@ichxorya](https://prove2.me/submissions/6670983d-5876-4e79-baf6-bcb8c037de3f) · 2026-12-16 · [Lean proof](../../integrations/mission-proofs/live/side/cut-arithmetic-periodicity/optimal-period.lean)

  The explicit CUT sequence has least positive additive period 12, increment 8 and earliest starting pile 7 for that period, leaving the game recurrence to a separate proof. OpenAI Codex and Cinna Davis gave the written calculation for the two games of Dailly, Duchêne, Larsson and Paris. @ichxorya proved optimality in Lean by checking the twelve residue classes. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/c92bea2652da44079f45dbf1cf29878f7a269daa/results/cut-arithmetic-periodicity/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
