# Ferreira–Simon's diagonal Mittag–Leffler conjecture

The function $`\alpha\mapsto E_{\alpha,\alpha}(-1)`$ is strictly increasing throughout $`0<\alpha<1`$:

```math
E_{\alpha,\alpha}(-1)\lt E_{\beta,\beta}(-1)
\qquad(0<\alpha<\beta<1).
```

This proves the full conjecture in Remark 5(b) of Ferreira and Simon, [*Mittag-Leffler functions and convex ordering*, arXiv:2512.04940v1](https://arxiv.org/pdf/2512.04940v1), printed page 14. The argument minus one is part of the original statement; the proof covers the whole real parameter interval.

**Later proof.** In [version 2, Remark 6(c), page 20](https://arxiv.org/pdf/2512.04940v2#page=20), Castillo, Ferreira and Simon derive this strict increase from a comparison valid for all positive $x$. Setting $x=1$ removes the first term and leaves the negative of the diagonal value. The [first version](https://arxiv.org/pdf/2512.04940v1#page=14) is the source of the question.

The classical Pollard integral expresses the diagonal value as an expectation. Its classical sine quantile has a logarithm whose absolute value strictly decreases with the parameter. Pairing reciprocal quantiles gives a bounded integrand with a definite derivative sign. The resulting pointwise comparison proves strict monotonicity, the endpoint limits zero and $`1/e`$, and the source's proposed bound on a crossing point.

- [Lean formalization](FORMALIZATION.md)
- [Complete proof](PROOF.md)
- [Sources and exact-scope comparisons](SOURCES.md)
- [Independent priority audit](PRIOR-AUDIT.md)
- [Independent mathematical audit](AUDIT.md)
- [Issue 171](https://github.com/1337isnot1337/solved-conjectures/issues/171)

The analytic proof uses no numerical tests or computer algebra. The independent audit reconstructs the integral normalization, quantile Jacobian, parameter derivative and strict integral comparison. The classical quantile is credited to James's *Lamperti-type laws*.

The complete proof passed independent internal review. No earlier resolution was found in the sources checked. Search limits and a later paper available only through an extracted version are recorded explicitly. The endpoint limits and crossing consequence are not separate resolution claims.

**Lean status:** full. Lean proves the diagonal inequality on the open interval $(0,1)$ with no assumed theorem. It also proves Pollard’s integral formula and both endpoint limits. The bound on the crossing point is not formalized. [Lean scope](FORMALIZATION.md).

## Prove2Me submissions

- [Comparison at every pair of parameters in the unit interval](../../integrations/prove2me/missions/ferreira-simon-diagonal/goal.lean) · [@vincentmele](https://prove2.me/submissions/0ae8d7bd-3aa4-4a88-932d-53f7992080eb) · 2026-12-23 · [Lean proof](../../integrations/mission-proofs/live/ferreira-simon-diagonal.lean)

  For all 0 < a < b < 1, the diagonal Mittag–Leffler values satisfy E_{a,a}(−1) < E_{b,b}(−1), proving Ferreira–Simon Remark 5(b). @AlexisFimeyer formalized the integral comparison. @FarzanAhmedHossain proved Pollard’s representation with Claude Opus 5.6 using Laplace uniqueness lemmas adapted from @soup. @vincentmele combined and ported the proofs. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/5ccd1c9ba25c19d010373436f2258577fdd1487b/lean/Conjectures/FerreiraSimonPollard.lean) · [Conditional reduction](https://github.com/1337isnot1337/solved-conjectures/blob/8a5932101500ef24c04dd2dca8a873c34ccc9022/lean/Conjectures/FerreiraSimonDiagonal.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
