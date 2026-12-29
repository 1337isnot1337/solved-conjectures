# Pantone–Bóna’s second-smallest-terminal asymptotic conjecture

**Proved.** The number of permutations avoiding `12345`, `12354`, `12453`, and `23451` is asymptotic to $9^n/n^3$ times exactly $9\sqrt3/(16\pi)$.

This is Conjecture 6.1, the $A_{5,2}$ case. A shared interval of admissible values is forced to decrease, which makes its contribution to long tails small enough to control. As in the distinct third-largest-terminal case, one-entry tails supply the whole leading term.

- [Complete written proof](PROOF.md)
- [Sources and independent audit](AUDIT.md)
- [Finite exact checks](verify.py)
- [Discovery and review, issue #383](https://github.com/1337isnot1337/solved-conjectures/issues/383)

**Lean status:** complete. The [external proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pantone-bona-second-smallest-terminal/README.md#external-lean-proof-of-the-mission-goal) verifies the exact leading term in Conjecture 6.1 for the four length-five patterns above. The written argument has had internal review. We make no claim of external refereeing or exclusive priority.

## External Lean proof of the mission goal

[Exact leading term for the original length-five conjecture](../../integrations/prove2me/missions/pantone-bona-second-smallest-terminal/goal.lean) · [Lean proof](../../integrations/mission-proofs/Prove2MeSecondSmallestTerminalAvoidance_explicit_leading_term.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6 and Claude Opus 5.5. This gives the leading term $`\frac{9\sqrt3}{16\pi}\,9^n n^{-3}`$ for the length-five class above. Conjecture 6.1 asks only that some constant exists. Regev’s asymptotic for permutations avoiding `1234`, cited in the written proof, is proved in the file. Other pattern lengths are not part of the statement. The [largest-terminal proofs](../pantone-bona-asymptotic/README.md) concern a different class. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me verification on 28 December 2026

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/pantone-bona-second-smallest-terminal/goal.lean) · [@garyholm](https://prove2.me/submissions/fd37b079-2cdc-4715-a528-e847a670248d) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/pantone-bona-second-smallest-terminal.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#second-smallest)

The number of permutations avoiding 12345, 12354, 12453 and 23451 is asymptotic to $`(9\sqrt{3}/(16\pi))9^n/n^3`$. The submission adapts Jaaaayden’s proof and uses the two Prove2Me theorems for the second-largest case.
