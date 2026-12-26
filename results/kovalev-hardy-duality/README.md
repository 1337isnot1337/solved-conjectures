# Kovalev's conjecture

We disprove Conjecture 6.1 in Leonid V. Kovalev's *Hardy-type norms of matrices*, [arXiv:2607.17373v1](https://arxiv.org/abs/2607.17373), printed page 9. It constructs positive diagonal counterexamples to the conjecture's lower inequality in every matrix order at least 500001. The argument is uniform in the order; no list of finite-dimensional checks is used.

The conjecture proposes two inequalities between a spherical fourth-moment norm and the dual of the spherical first-moment norm. A supporting functional, with the source's normalized trace pairing, gives matrices whose dual norm is exactly one. For an input with one large singular value and many equal small singular values, conditional Jensen and the variance of a chi-square average reduce the disputed bound to two fixed one-dimensional Gaussian integrals. Classical modified-Bessel formulas and elementary rational estimates then give a strictly positive separation from the conjectured constant.

The lower inequality is false, which refutes the full conjunction. This package does not settle the remaining upper inequality or determine the smallest possible counterexample dimension. The threshold 500001 is chosen to keep the uniform proof simple.

## Evidence

- [Complete analytic proof](PROOF.md), including the explicit matrix family and all constant estimates.
- [Primary sources and reading record](SOURCES.md).
- [Independent source and prior-resolution audit](PRIOR_AUDIT.md).
- [Independent mathematical review](ALGEBRA_REVIEW.md).
- [Root mathematical and arithmetic review](ROOT_REVIEW.md).
- [Supplementary exact arithmetic](verify.py) and [recorded output](check-output.json).
- [Independently written constant checker](review_constants.py).
- [GitHub discussion](https://github.com/1337isnot1337/solved-conjectures/issues/209).

## Reproduction

```bash
python3 verify.py
python3 review_constants.py
```

Both checkers use only Python's standard library and exact rational arithmetic. They verify the finite comparisons in the written analytic proof. The proof's positive separation above the rational upper bound for the conjectured threshold is

```math
\frac{8370960719747393508158728849}
{20430400000000000000000000000000}>0.
```

The first independent mathematical review and the separate source/priority audit passed. **Lean status:** full. Lean proves the violation in every matrix order at least 500001, for the norms of the source and with no assumed theorem. [Formalization scope](FORMALIZATION.md). The current audit found no earlier resolution within its documented coverage.

## Prove2Me submissions

- [A strict lower-bound violation at every sufficiently large order](../../integrations/prove2me/missions/kovalev-hardy-duality/goal.lean) · [@vincentmele](https://prove2.me/submissions/e5ddb41f-26eb-4ef9-97c6-9a43fc3dd1bf) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/kovalev-hardy-duality.lean)

  For every matrix order at least 500,001, a real diagonal matrix with positive entries violates the lower Hardy norm inequality in Kovalev’s Conjecture 6.1, refuting the conjunction and leaving the upper inequality open. @vincentmele ported @FarzanAhmedHossain’s Lean disproof with Claude Opus 5.6, which builds on the counterexample and earlier rational and fourth-moment certificates of OpenAI Codex and Cinna Davis. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/a09c59d2c725b7cc73ae64009b4318fb0e6e024e/lean/Conjectures/KovalevHardyDuality.lean) · [Rational certificate](https://github.com/1337isnot1337/solved-conjectures/blob/72c5ba2a0199b7e49432f7a038db831d24a78a6a/lean/Conjectures/KovalevRationalCertificate.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
