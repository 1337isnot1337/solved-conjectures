# Han–Sabag–Kostina–Hassibi's conjecture

**Earlier result.** The Lyapunov positivity conjecture is false as a consequence of Jin, Li, Hara and Chen’s August 2026 construction. The [derivation](PRIOR-CONSEQUENCE.md) gives a three-mode instance of power 48 against a sparse infimum of 50. This unranked supplement preserves the separate two-mode rational witness and its Lean verification. [Earlier construction](https://arxiv.org/html/2608.29511v1#S4.SS3).

Status: complete written disproof; the full counterexample, exact sparse infimum and open-family gap are [Lean-checked](../../lean/Conjectures/HanSabagCounterexample.lean). The exact infimum for each assignment is also formalized. The standalone source, all-owned axiom audit and stock-kernel replay passed; the merged-package gate is pending.

The Lyapunov positivity conjecture in [arXiv:2406.17196v2](https://arxiv.org/pdf/2406.17196v2), Conjecture 1, is false. The [proof](PROOF.md) constructs a rational feasible encoder of power $`23825/22491`$, while every encoder with exactly one nonzero entry per column has infimal power at least $`481/441`$. The strict gap is $`706/22491`$.

All four possible source-to-channel assignments are treated with arbitrary nonzero encoder coefficients. A symbolic calculation also gives an open interval of channel gains with the same failure. The argument refutes the full universal matrix conjecture and does not depend on a numerical optimization, a sampled parameter range, or failure of an infimum to be attained.

The claim concerns the stated matrix optimization. It does not assert a separate resolution of the general communication-code stabilization problem.

## Files

- [PROOF.md](PROOF.md): complete disproof and open family.
- [SOURCES.md](SOURCES.md): original statement and bounded prior-art audit.
- [ALGEBRA_REVIEW.md](ALGEBRA_REVIEW.md): independent source and mathematical review.
- [ANALYSIS_REVIEW.md](ANALYSIS_REVIEW.md): second independent review.
- [verify.py](verify.py): exact rational and symbolic diagnostics.

Run `python3 verify.py` with SymPy installed. The shared Lean module checks the full matrix counterexample, all four individual assignment infima and the open-family uniform gap.

Research coordination: [issue 197](https://github.com/1337isnot1337/solved-conjectures/issues/197).

## Prove2Me submissions

- [The actual rational encoder beats the exact infimum of all sparse encoders](../../integrations/prove2me/missions/han-sabag-kostina-hassibi/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_6f/hex_83/Sol_Prove2MeHanSabagRationalTwoModeGap_exact_rational_gap.lean) · [@sakusakushiitake](https://prove2.me/submissions/1fe114bb-cd30-4a81-9850-bf8a498ff9ae) · 2026-12-10. Reuses Lean code from this repository. @sakusakushiitake ported selected repository Lean matrix lemmas and supplied the quadratic-form and entrywise Lyapunov arguments for the mission. Jin, Li, Hara and Chen’s earlier construction already implies the general disproof. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HanSabagCounterexample.lean)

**Supporting statements**

- [The strict gap persists across the explicit interval](../../integrations/prove2me/missions/han-sabag-kostina-hassibi/open-gain-family.lean) · [@ichxorya](https://prove2.me/submissions/4ac155a4-7452-4446-9017-cd8a61eb94d3) · 2026-12-11 · [Lean proof](../../integrations/mission-proofs/live/side/han-sabag-kostina-hassibi/open-gain-family.lean)

  For every positive h with 1360/567 < h² < 4675/1296, stable parameters (4/5,3/5) and gains (h,1), the specified dense encoder with powers (73/(27h²),3/17) is feasible and beats the infimum over feasible encoders with exactly one nonzero entry per column. @ichxorya formalized the open-gain family of Cinna Davis’s two-mode counterexample. Jin, Li, Hara and Chen’s earlier construction already implies the general disproof. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/han-sabag-kostina-hassibi/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
