# Alexandersson’s parking-function excedance conjecture

**Refuted.** The excedance enumerator of parking functions of length 17 is not real-rooted. This disproves the unrestricted claim in [Alexandersson’s 2026 open-problem list](https://www.symmetricfunctions.com/realRootedOpenProblems.htm) that these polynomials are real-rooted and consecutively interlacing.

**Matching witness.** [Alexandersson’s list](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/c99f6aa4da5e9d584c62203228f734d67c5acb33/tex-source/realRootedOpenProblems.tex#L805-L836) credits Jivin Meena with the same strict-excedance example at length 17 and the same Laguerre inequality test at $`-1/5`$. The [project’s proof](https://github.com/1337isnot1337/solved-conjectures/blob/af75f5c5f76593313d9a2af62780c1dd2f035646/results/alexandersson-parking-excedance/PROOF.md) is dated 24 November 2026. [Alexandersson’s bibliography](https://github.com/PerAlexandersson/symmetricfunctions.com/commit/1c0521e2390fcbddf68f373bc1cc40bcf788c4bf) dates Meena’s communicated note 2 December. These dates record the two sources and leave discovery order open.

A counting recurrence produces the coefficients exactly. At `t = −1/5`, the polynomial violates the Laguerre inequality required of any real-rooted polynomial. A separate counting recurrence agrees on the coefficients. Neither method estimates roots numerically.

- [Lean formalization](FORMALIZATION.md)
- [Proof and rational certificate](PROOF.md)
- [Attribution, source search, and independent audit](AUDIT.md)
- [Exact checker](verify.py)
- [Discovery and review, issue #106](https://github.com/1337isnot1337/solved-conjectures/issues/106)

Run `python3 results/alexandersson-parking-excedance/verify.py` from the repository root. Internally reviewed computer-assisted disproof.

**Lean status:** full. Lean proves the marked counting recurrence and its bijection with actual parking words, identifies the exact length-17 coefficient row, and proves the existence of a nonreal root.

## Prove2Me submissions

- [The actual parking-word enumerator has a nonreal root](../../integrations/prove2me/missions/alexandersson-parking-excedance/goal.lean) · [Lean port](../../integrations/mission-proofs/live/alexandersson-parking-excedance.lean) · [@vincentmele](https://prove2.me/submissions/3078d0eb-9167-407f-994d-f722e9efa7be) · 2026-12-20. OpenAI Codex and Cinna Davis supplied the mathematical argument. AlexisFimeyer formalized it in Lean, using Cinna Davis’s word model and Laguerre certificate. Lyra reduced the certificate’s memory requirements. @vincentmele ported the five modules and proved the polynomial identification. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/AlexanderssonParkingExcedance.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
