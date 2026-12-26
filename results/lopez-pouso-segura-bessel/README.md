# López Pouso–Segura's conjectures

**Lean status:** partial. The direct proofs establish the sign, strict monotonicity and limits for E and K. The proof of K derives the estimates for C internally. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-254).

Proofs of Conjectures 2, 5, and 8 in Óscar López Pouso and Javier Segura, *Uniform relations between the Gauss–Legendre nodes and weights*, Journal of Inequalities and Applications (2025), article 40. [Published source](https://doi.org/10.1186/s13660-025-03283-w) · [Issue 177](https://github.com/1337isnot1337/solved-conjectures/issues/177).

For the source's three sequences formed from the positive zeros of the Bessel function of order zero and their derivative weights, the proof establishes every asserted sign, strict monotonicity, and exact limit. A positive-measure representation gives convexity of the inverse squared-phase derivative. Trapezoidal errors prove the first two monotonicity statements; a resolvent identity and a weighted-average identity finish the constants and third sequence.

The three closely related assertions are counted together as one named result. The remaining finite-degree Gauss–Legendre conjectures are outside its scope.

- [Complete proof](PROOF.md)
- [Source and prior-resolution audit](SOURCES.md)
- [Independent root review](ROOT_REVIEW.md)
- [Independent algebra review](ALGEBRA_REVIEW.md)
- [Exact identity checker](verify.py) and [check record](CHECKS.md)

Both internal mathematical reviews found no substantive gap. No earlier resolution was located in the documented searches; the audit states its access limits. The exact checks supplement the analytic argument and are not a proof by finite enumeration. Lean proves strict convexity for nonzero positive mixtures of the source rational kernel and, conditionally on its ODE and positivity hypotheses, for the inverse-phase derivative through zero, assuming endpoint continuity. It partially verifies all three sequences: under explicit inverse-phase convexity, antiderivative, positive-weight and endpoint hypotheses, it proves their signs and strict monotonicity. Lean also derives all three exact limits from the stated zero and weight asymptotics, positivity, and the explicit deviation-sum constant; divergence of the weight sums follows in Lean. Connecting these hypotheses to Bessel functions and zeros and proving that constant remain unformalized in the shared package; the full repository gate is pending. External Lean proofs of Conjectures 5 and 8 are [recorded separately](#external-lean-proofs-of-mission-statements).

## External Lean proofs of mission statements

[Conjecture 5 for the sequence E](../../integrations/prove2me/missions/lopez-pouso-segura-bessel/e-negative-decreasing.lean) · [Lean proof](../../integrations/mission-proofs/e_negative_decreasing.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is Conjecture 5 of the source: for the positive zeros of $`J_0`$ with weights $`J_1^{-2}`$ at those zeros, the sequence $`E`$ is negative, strictly decreasing and tends to $`-\pi^2/6`$. The zero sequence is a hypothesis: a strictly increasing sequence whose values are exactly the positive zeros of $`J_0`$, with $`J_1`$ nonzero at each. $`J_0`$ and $`J_1`$ are defined by their power series. Conjecture 2 for $`C`$, the mission goal, is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

[Conjecture 8 for the sequence K](../../integrations/prove2me/missions/lopez-pouso-segura-bessel/k-positive-increasing.lean) · [Lean proof](../../integrations/mission-proofs/k_positive_increasing.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is Conjecture 8 of the source: with the same zeros and weights, the sequence $`K`$ is positive, strictly increasing and tends to $`\pi^2/12`$. The zero sequence is the same hypothesis. Conjecture 2 for $`C`$, the mission goal, is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
