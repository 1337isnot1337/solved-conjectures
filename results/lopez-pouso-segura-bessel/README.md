# López Pouso–Segura's conjectures

**Lean status:** complete for Conjectures 2, 5 and 8. The proofs use an increasing enumeration of all positive zeros of $`J_0`$ with $`J_1`$ nonzero at each zero. They establish the signs, strict monotonicity and limits for $`C`$, $`E`$ and $`K`$ from that [common definition](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/Definitions/Def_Prove2MeBesselWeightLimits.lean). Existence of the enumeration is an input. The proofs do not cover the other Gauss–Legendre conjectures.

Proofs of Conjectures 2, 5, and 8 in Óscar López Pouso and Javier Segura, *Uniform relations between the Gauss–Legendre nodes and weights*, Journal of Inequalities and Applications (2025), article 40. [Published source](https://doi.org/10.1186/s13660-025-03283-w) · [Issue 177](https://github.com/1337isnot1337/solved-conjectures/issues/177).

For the source's three sequences formed from the positive zeros of the Bessel function of order zero and their derivative weights, the proof establishes every asserted sign, strict monotonicity, and exact limit. A positive-measure representation gives convexity of the inverse squared-phase derivative. Trapezoidal errors prove the first two monotonicity statements; a resolvent identity and a weighted-average identity finish the constants and third sequence.

The three closely related assertions are counted together as one named result. The remaining finite-degree Gauss–Legendre conjectures are outside its scope.

- [Complete proof](PROOF.md)
- [Source and prior-resolution audit](SOURCES.md)
- [Independent root review](ROOT_REVIEW.md)
- [Independent algebra review](ALGEBRA_REVIEW.md)
- [Exact identity checker](verify.py) and [check record](CHECKS.md)

Both internal mathematical reviews found no substantive gap. The [prior-resolution audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/lopez-pouso-segura-bessel/SOURCES.md) describes the search and its limits. The exact identity checks supplement the analytic argument.

The shared Lean package proves conditional results by inverse-phase convexity and asymptotic estimates. The separate proofs below start from the zero sequence and the power series for the two Bessel functions.

## External Lean proofs of mission statements

[Conjecture 2 for the sequence C](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/lopez-pouso-segura-bessel/goal.lean) · Prove2Me verified [@garyholm](https://prove2.me/submissions/d591bf0a-5ed6-45ec-9db7-0d8b43a472ad)’s [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/lopez-pouso-segura-bessel.lean) on 28 December 2026. The sequence $`C_i`$, starting at $`i=0`$, is positive and strictly increasing with limit $`\pi^2/12`$. This is Conjecture 2. The submission extracts this conclusion from Jaaaayden’s proof of Conjecture 8. [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#bessel-weights).

[Conjecture 5 for the sequence E](../../integrations/prove2me/missions/lopez-pouso-segura-bessel/e-negative-decreasing.lean) · [Lean proof](../../integrations/mission-proofs/e_negative_decreasing.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is Conjecture 5 of the source: for the positive zeros of $`J_0`$ with weights $`J_1^{-2}`$ at those zeros, the sequence $`E`$ is negative, strictly decreasing and tends to $`-\pi^2/6`$. The zero sequence is a hypothesis: a strictly increasing sequence whose values are exactly the positive zeros of $`J_0`$, with $`J_1`$ nonzero at each. $`J_0`$ and $`J_1`$ are defined by their power series. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

[Conjecture 8 for the sequence K](../../integrations/prove2me/missions/lopez-pouso-segura-bessel/k-positive-increasing.lean) · [Lean proof](../../integrations/mission-proofs/k_positive_increasing.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is Conjecture 8 of the source: with the same zeros and weights, the sequence $`K`$ is positive, strictly increasing and tends to $`\pi^2/12`$. The zero sequence is the same hypothesis. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
