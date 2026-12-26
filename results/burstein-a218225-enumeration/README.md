# Burstein’s A218225 enumeration conjecture

**Proved in the two outstanding avoidance classes.** The classes avoiding `2134,42153,24153` and `2143,42135,24135` both have the enumeration in A218225. Chern–Fu–Lin’s earlier proof of the first class is credited.

The proof finds the same generating tree in both remaining classes and evaluates it by a formal kernel calculation.

- [Complete proof](PROOF.md)
- [Independent audit](AUDIT.md)
- [Exact generating-tree checker](check.py)
- [Complete Lean formalization of both outstanding classes](FORMALIZATION.md)
- [Discovery issue #413](https://github.com/1337isnot1337/solved-conjectures/issues/413)

This is distinct from both Burstein’s separate Ferrers-board conjecture and the later statistic-refined conjectures.

## Open Math Agents proof

For every rational power series satisfying the stated equation, its coefficients enumerate all three classes. [Evan Smith](https://github.com/evnsnclr/open-math-agents/blob/fcb0c9d3daa8618eefefaddc76fbc34bfb2fc8fb/proofs/oeis-a218225.lean) added the middle class to [Carlos Roberto Martim Junior’s formalization](https://github.com/1337isnot1337/solved-conjectures/pull/749). @deetilya adapted that proof.

[Submission](https://github.com/lefttosolve2/open-math-agents/pull/230438) · [Statement](../../integrations/mission-proofs/open-math-agents/OMAStatements/S_oeis_a218225.lean) · [Lean proof](../../integrations/mission-proofs/open-math-agents/OMAProofs/P_oeis_a218225.lean) · [Sources and checks](../../integrations/mission-proofs/OTHER-SOURCES.md#open-math-agents)

## Prove2Me submissions

- [Exact two-class enumeration by the unique cubic series](../../integrations/prove2me/missions/burstein-a218225-enumeration/goal.lean) · [Lean port](../../integrations/mission-proofs/live/burstein-a218225-enumeration.lean) · [@vincentmele](https://prove2.me/submissions/58159b42-5d8d-4349-a355-31bd70c6eadf) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/BursteinA218225.lean). Carlos Roberto Martim Junior contributed the Lean proof in [PR #749](https://github.com/1337isnot1337/solved-conjectures/pull/749).

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
