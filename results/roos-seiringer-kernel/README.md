# Roos–Seiringer’s conjecture

**Lean status:** partial. The normalized radial kernel is positive at every positive argument and has right limit zero. The identification with the original radial average and scaling to every positive chemical potential remain written steps. [Prove2Me](https://prove2.me/submissions/f56b7847-196d-4990-81eb-7072eb231607). [Scaling](https://github.com/1337isnot1337/solved-conjectures/blob/f1476112266b8190a7f01a596ff6c089d9256ab2/results/roos-seiringer-kernel/PROOF.md#L36-L44).

Proof of the radial Dirichlet kernel nonnegativity asserted in §5, immediately after Lemma 5.1, of Roos and Seiringer, *BCS Critical Temperature on Half-Spaces*, Archive for Rational Mechanics and Analysis **249** (2025), article 20, [DOI 10.1007/s00205-025-02088-x](https://link.springer.com/article/10.1007/s00205-025-02088-x).

The proved assertion is stronger: the kernel is strictly positive at every positive real argument, and vanishes at zero. This is the entire scalar assertion from the source, not a finite-dimensional subcase of a conjecture over arbitrary dimensions.

The proof is essentially computer assisted. An exact entire series supplies the small-argument proof. A positive truncation of the arccoth integral supplies the unbounded large-argument proof. The remaining whole interval is covered by 184 rigorously positive closed intervals, using an analytic derivative bound and outward-rounded integer arithmetic.

- [Complete proof](PROOF.md)
- [Exact standard-library verifier](verify.py)
- [Source record](SOURCES.md)
- [Independent current priority audit](PRIOR_AUDIT.md)
- [Independent mathematical review](ALGEBRA_REVIEW.md)
- [Independent root review](ROOT_REVIEW.md)
- [Recorded exact certificate output](check-output.json)
- [GitHub issue 204](https://github.com/1337isnot1337/solved-conjectures/issues/204)

To reproduce the certificate:

```sh
python3 verify.py
```

Expected final status: `ALL_CONTINUOUS_INTERVAL_CHECKS_PASSED`.

The complete proof, independent mathematical review, independent root replay, and independent current prior-resolution audit have passed. The priority audit found no prior resolution within its documented coverage. The proof uses computer assistance and awaits external peer review.

## External Lean proof of the mission goal

[Positivity and the right-hand limit at zero for the normalized kernel](../../integrations/prove2me/missions/roos-seiringer-kernel/goal.lean) · [Lean proof](../../integrations/mission-proofs/positive_kernel.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The mission fixes $`\mu=1`$. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Strict positivity for all positive radii and the continuous value at zero](../../integrations/prove2me/missions/roos-seiringer-kernel/goal.lean) · [@vincentmele](https://prove2.me/submissions/f56b7847-196d-4990-81eb-7072eb231607) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/roos-seiringer-kernel.lean)

  The Roos–Seiringer radial Dirichlet kernel at μ = 1 is strictly positive for every positive argument and tends to zero from the right at zero. OpenAI Codex and Cinna Davis proved the radial kernel estimate. @vincentmele added a submission wrapper to Jaaaayden’s Lean proof with Claude Opus 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7db2b1c7dffd510737e2a6d4b198e8c6266adc78/integrations/mission-proofs/positive_kernel.lean) · [Scaling argument](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/roos-seiringer-kernel/PROOF.md#L38-L44)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
