# Cyrusian–Kaplan’s ordinarization quasipolynomial question

**Related earlier work.** Akul Kumar, *Monotonicity and Enumeration at Fixed Ordinarization Number*, Zenodo, created 22 November 2026, [doi:10.5281/zenodo.24430898](https://doi.org/10.5281/zenodo.24430898), proves eventual monotonicity in the genus at every fixed ordinarization number, two days before this result was posted. Cite that preprint for eventual monotonicity. The quasipolynomial valid at every positive genus is not in it.

**[Answer to Remark 3.7](https://arxiv.org/pdf/2506.10222v2#page=8).** Proves a genus quasipolynomial for every fixed positive ordinarization number, valid at every positive genus, and eventual strict monotonicity.

- [Lean verification and receipts](FORMALIZATION.md)
- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #467](https://github.com/1337isnot1337/solved-conjectures/issues/467)

## Prove2Me submissions

- [The count at every positive genus and the degree in every residue](../../integrations/prove2me/missions/cyrusian-kaplan-ordinarization/goal.lean) · [Lean port](../../integrations/mission-proofs/live/cyrusian-kaplan-ordinarization.lean) · [@vincentmele](https://prove2.me/submissions/da286c4f-0795-4c0b-bab6-93dd1b3b98b9) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/CyrusianKaplanFullCheckpoint.lean). Akul Kumar proved eventual monotonicity earlier.

**Supporting statements**

- [Strict increase from a genus depending on r](../../integrations/prove2me/missions/cyrusian-kaplan-ordinarization/eventually-strict.lean) · [@vincentmele](https://prove2.me/submissions/4c9f20b9-00dd-4328-9818-0e06c444d8f1) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/cyrusian-kaplan-ordinarization/eventually-strict.lean)

  For each fixed positive ordinarization number r, the number of numerical semigroups of genus g and ordinarization number r increases strictly from g to g + 1 for all sufficiently large g. Akul Kumar proved eventual monotonicity earlier. OpenAI Codex and Cinna Davis gave a second argument using the encoding of Cyrusian, Kaplan and Bras-Amorós. @vincentmele ported the Lean proof and identified the two counting functions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/9d56548914c285fda74303bdd9de1cf6d5bd4bd6/lean/Conjectures/CyrusianKaplanFullCheckpoint.lean) · [Earlier monotonicity proof](https://doi.org/10.5281/zenodo.24430898)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
