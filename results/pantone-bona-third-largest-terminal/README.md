# Pantone–Bóna’s third-largest-terminal asymptotic conjecture

**Proved.** The number of permutations avoiding `12345`, `12354`, `13452`, and `23451` is asymptotic to $9^n/n^3$ times exactly $9\sqrt3/(16\pi)$.

This is Conjecture 6.2 in the original paper. A shape-location identity for Robinson–Schensted and a shared band for longer suffixes isolate the one-entry tail as the entire leading contribution. The same method covers the third-largest-terminal family at every fixed pattern length at least five.

- [Complete written proof](PROOF.md)
- [Sources and independent audit](AUDIT.md)
- [Finite exact checks](verify.py)
- [Discovery and review, issue #382](https://github.com/1337isnot1337/solved-conjectures/issues/382)

**Lean status:** complete. The [external proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pantone-bona-third-largest-terminal/README.md#external-lean-proof-of-the-mission-goal) verifies the exact leading term in Conjecture 6.2 for the four length-five patterns above. The extension to greater lengths remains a written result. The written argument has had internal review. We make no claim of external refereeing or exclusive priority.

## External Lean proof of the mission goal

[Exact leading term for the original length-five conjecture](../../integrations/prove2me/missions/pantone-bona-third-largest-terminal/goal.lean) · [Lean proof](../../integrations/mission-proofs/Prove2MeThirdLargestTerminalAvoidance_explicit_leading_term.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6 and Claude Opus 5.5. This gives the leading term $`\frac{9\sqrt3}{16\pi}\,9^n n^{-3}`$ for the length-five class above. Conjecture 6.2 asks only that some constant exists. Regev’s asymptotic for permutations avoiding `1234`, cited in the written proof, is proved in the file. The extension to every fixed pattern length at least five is a separate mission statement and is not proved in this file. The [largest-terminal proofs](../pantone-bona-asymptotic/README.md) concern a different class. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

Prove2Me verified [@garyholm’s submission](https://prove2.me/submissions/475788ed-3140-427d-bfe9-f20ef92ab5ca) on 27 December 2026. The submitter renamed the last theorem to `solution` and changed “admit a witness” to “have a witness” in a comment.
