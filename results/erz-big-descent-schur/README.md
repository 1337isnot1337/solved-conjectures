# Elizalde–Rivera–Zhuang’s big-descent Schur-positivity conjecture

**Lean status:** complete. For every length and every positive avoidance parameter, the big-descent enumerator has nonnegative integral Schur coefficients independent of the alphabet size. The refinement by exact longest increasing subsequence length is separate. [Prove2Me](https://prove2.me/submissions/f2f55fc5-b20f-4393-957d-3c2ef0169aee).

**Related earlier work.** Ryutaro Yonezu, *An Explicit Schur Expansion for Big-Descent Quasisymmetric Functions of 123-Avoiding Permutations*, Zenodo, created 8 November 2026, [doi:10.5281/zenodo.24053986](https://doi.org/10.5281/zenodo.24053986), proves the length-three case of Conjecture 4.9 with an explicit Schur expansion. Cite that preprint for that case. Longer increasing patterns and the refinement by exact longest increasing subsequence are not in it.

For all $`n\ge0`$ and $`m\ge1`$, the big-descent fundamental quasisymmetric function of permutations avoiding the increasing pattern of length $`m`$ is symmetric and Schur-positive. The same holds when the length of the longest increasing subsequence is fixed exactly. This proves Conjecture 4.9 in *Counting Pattern-Avoiding Permutations by Big Descents*. [Original conjecture](https://arxiv.org/pdf/2408.15111#page=29) · [Journal article](https://doi.org/10.1007/s00026-026-00805-1)

Compressing colored decreasing runs turns the length of the longest increasing subsequence into the first row length in the Robinson–Schensted–Knuth correspondence. An alternating binomial transform of standard-tableau dimensions then gives nonnegative Schur coefficients.

**Later work.** [Zixuan He’s Theorem 1](https://worldresearchstate.com/research/papers/WRS-P000352/v/1/paper.pdf#page=5) also gives Schur positivity on each layer with a specified longest increasing subsequence length. Summing the layers of length less than $`m`$ gives Conjecture 4.9. Theorem 2 on the same page also classifies the symmetry cases in Question 4.7 for forbidden sets of length-three patterns. See the [30 November registration](https://api.datacite.org/dois/10.5281/zenodo.24668281).

[Proof](PROOF.md) · [Independent review and sources](AUDIT.md) · [Exact regression verifier](verify.py) · [Two-color and higher-Durfee checks](check_review.py) · [Research issue #330](https://github.com/1337isnot1337/solved-conjectures/issues/330)

If you use this result, please credit the conjecture authors and Cinna Davis’s proof, and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erz-big-descent-schur/PROOF.md).

## External Lean proof of the mission goal

[Schur positivity for every length and every positive avoidance parameter](../../integrations/prove2me/missions/erz-big-descent-schur/goal.lean) · [Lean proof](../../integrations/mission-proofs/all_avoidance_lengths.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Nonnegative Schur expansion stable in the number of variables](../../integrations/prove2me/missions/erz-big-descent-schur/goal.lean) · [@vincentmele](https://prove2.me/submissions/f2f55fc5-b20f-4393-957d-3c2ef0169aee) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/erz-big-descent-schur.lean)

  For every n ≥ 0 and m ≥ 1, the big-descent fundamental enumerator of permutations of n avoiding the increasing pattern of length m has nonnegative integer Schur coefficients independent of the alphabet size. Ryutaro Yonezu proved the length-three case earlier. Jaaaayden used Claude Opus 5.6 in an automated harness to formalize the all-length result from Cinna Davis’s project. @vincentmele ported the proof to Prove2Me. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7db2b1c7dffd510737e2a6d4b198e8c6266adc78/integrations/mission-proofs/all_avoidance_lengths.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
