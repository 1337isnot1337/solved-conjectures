# Dospolova–Germanskov–Zaporozhets's conjecture

We disprove Conjecture 3.6 in Maria Dospolova, Mikhail Germanskov, and Dmitry Zaporozhets, [*On Steiner entire function*, arXiv:2507.11626v1](https://arxiv.org/html/2507.11626v1#S3.SS4).

The conjecture says that positivity, the normalization $`a_0=1`$, and

```math
a_k^2\geq\frac{k+1}{k}a_{k-1}a_{k+1}\qquad(k\geq1)
```

characterize the intrinsic-volume sequences of infinite-dimensional Gaussian-bounded compact convex sets in a separable real Hilbert space.

For every real $`c>0`$, the sequence $`a_k=c^k/k!`$ satisfies all those inequalities with equality. Nevertheless it cannot be the intrinsic-volume sequence of any such set. The proof uses Vitale's normalized intrinsic-volume ratios and a strict comparison between the expected global Gaussian range and deterministic local oscillation. It permits bounded but discontinuous Gaussian processes.

The full universal conjecture is refuted by an entire family of positive infinite sequences. This is one resolution, not one result for each choice of $`c`$.

## Contents and status

- [PROOF.md](PROOF.md): the complete argument, including the countable separability step and all normalization constants.
- [NOVELTY.md](NOVELTY.md): the source and priority audit, including the recent papers and the important alternative deduction from Long's earlier theorems.
- [ANALYSIS_REVIEW.md](ANALYSIS_REVIEW.md): an independent mathematical and primary-source review.
- [ALGEBRA_REVIEW.md](ALGEBRA_REVIEW.md): a second independent mathematical and primary-source review.
- [ROOT_REVIEW.md](ROOT_REVIEW.md): final independent proof review, actual source-image inspection, and comparison with earlier results.
- [SOURCE_GLYPH_GATE.md](SOURCE_GLYPH_GATE.md): the resolved OCR ambiguity in an earlier theorem and its correction history.

Three independent mathematical reviews passed. No computation or Lean verification is part of the proof. Actual source-image inspection confirms that Vitale's Theorem 1 states a nonstrict inequality; its lower bar was lost in OCR. The bounded novelty audit and the distinction between the new strictness deduction and Long's earlier ingredients are documented in NOVELTY.md. No earlier explicit resolution or equivalent strict obstruction was found within the recorded search limits.

Coordination: [issue #199](https://github.com/1337isnot1337/solved-conjectures/issues/199).

**Lean status:** full. The proofs below establish the factorial equalities and nonrealizability for the same sequence.

A [partial Lean formalization](../../lean/Conjectures/DospolovaGermanskovZaporozhets.lean) checks the factorial equalities and the strict expected-range inequality against deterministic local-range limits for Gaussian processes under explicit assumptions. That module does not treat intrinsic volumes. The determinism and limit steps of the written argument remain outside the checks. An [external Lean proof](#external-lean-proof-of-the-mission-goal) outside this module proves that no nonempty compact convex set with $`V_1\lt\infty`$ in a separable real Hilbert space, of any dimension, has the intrinsic volumes $`c^k/k!`$ for any $`c>0`$, with intrinsic volumes defined from Steiner’s formula. Its statement does not include the equalities in the conjectured inequalities.

## Prove2Me submissions

The factorial sequence satisfies all the ultra-log-concavity inequalities with equality. The next two proofs use the same definition of the factorial sequence.

**Supporting statements**

- [Strict positivity and equality in every proposed test](../../integrations/prove2me/missions/dospolova-germanskov-zaporozhets/all-necessary-inequalities.lean) · [@jianyq](https://prove2.me/submissions/9928f669-0161-4d7d-b89c-ba220ee1e910) · 2026-12-14 · [Lean proof](../../integrations/mission-proofs/live/side/dospolova-germanskov-zaporozhets/all-necessary-inequalities.lean)

  For every c > 0 the sequence cᵏ/k! starts at 1, is positive and attains equality in every proposed ultra-log-concavity inequality, leaving geometric nonrealizability outside this proof. @jianyq used the factorial recurrence to verify the inequalities of Dospolova, Germanskov and Zaporozhets for the counterexamples of OpenAI Codex and Cinna Davis. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/ca195a285f5c5a8a915d58ec42096e9fb99232c5/results/dospolova-germanskov-zaporozhets/PROOF.md) · [Setup](https://github.com/1337isnot1337/solved-conjectures/blob/9176483da6b36fa8743d425513ad35bbf678b4fc/lean/Conjectures/DospolovaGermanskovZaporozhets.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of the mission goal

[No Gaussian-bounded compact convex body realizes the factorial sequence](../../integrations/prove2me/missions/dospolova-germanskov-zaporozhets/goal.lean) · [Lean proof](../../integrations/mission-proofs/factorial_sequences_impossible.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the nonrealizability half. For every real $`c>0`$, no nonempty compact convex subset $`K`$ of a separable real Hilbert space with $`V_1(K)\lt\infty`$ has $`V_k(K)=c^k/k!`$ for every $`k\ge0`$. Here $`V_k(K)`$ is the supremum of the $`k`$th Steiner coefficients of finite-dimensional compact convex subsets of $`K`$. The equalities in the proposed inequalities are separate theorems, `ultra_log_concavity_eq` in the shared module and the supporting statement above. The [verification run](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/README.md#reproduce-the-checks) checked the conjunction of jianyq’s equalities and this nonrealizability theorem on the same mission definitions. The shared `local_oscillation_strict_unconditional_bound` concerns Gaussian processes and has no intrinsic volumes. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
