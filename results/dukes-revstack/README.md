# Dukes’s revstack interlacing conjecture

**Proved in the full nondegenerate range.** Proves the strict interlacing throughout the full nondegenerate range n≥3 and records the small-n defect in the printed statement.

**Lean status:** full. Lean proves strict interlacing for every order from three on, with no assumed theorem. Exact finite checks cover the transitions through 127→128 and an analytic estimate covers the later ones. [Formalization scope](FORMALIZATION.md).

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #445](https://github.com/1337isnot1337/solved-conjectures/issues/445)
- [Exact finite bridge checker](check.py)

## Prove2Me verification on 28 December 2026

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/dukes-revstack/goal.lean) · [@Nickrobbins95](https://prove2.me/submissions/5b1759dc-4a78-4421-9935-f79574a3d88a) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/dukes-revstack.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#revstack)

For each order at least three, the two consecutive polynomials have simple negative roots that strictly interlace after removal of the common factor $`X`$. The [supporting bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#imported-statements) treats the negative-root inequality from index 64 onward.
