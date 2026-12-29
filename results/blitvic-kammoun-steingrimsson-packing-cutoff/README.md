# Blitvić–Kammoun–Steingrímsson packing cutoff question

**Lean status:** full. For every L at least two, two patterns of length 3L + 1 agree in the first L packing counts and differ at L + 1. This rules out an absolute cutoff. Whether a length-dependent cutoff suffices remains open. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#permutation-packing-cutoff).

For every $`L\ge2`$, two patterns of length $`3L+1`$ at the same overlap have identical packing counts through $`L`$ occurrences and different counts at $`L+1`$. This rules out every absolute cutoff. Whether a small cutoff depending on pattern length suffices remains open. [Part I, §7, item 8](https://arxiv.org/pdf/2610.29846v1#page=48)

[Delayed-divergence proof](PROOF.md) · [Independent review and sources](AUDIT.md) · [Window-count verifier](check.py) · [Tracking issue #374](https://github.com/1337isnot1337/solved-conjectures/issues/374)

If you use this result, please credit the problem authors and Cinna Davis’s proof, and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blitvic-kammoun-steingrimsson-packing-cutoff/PROOF.md).

**Related construction.** [Zixuan He’s Theorem 5](https://worldresearchstate.com/research/papers/WRS-P000407/v/1/paper.pdf#page=7) gives arbitrary delay at stride three. For first disagreement at $`a\ge2`$, He gives length $`3(a+2)`$. For $`a\ge3`$, setting $`L=a-1`$ here gives length $`3a-2`$. [Theorem 6](https://worldresearchstate.com/research/papers/WRS-P000407/v/1/paper.pdf#page=8) compares a pattern with the constant sequence one. The cutoff question allows arbitrary pairs. See the [30 November registration](https://api.datacite.org/dois/10.5281/zenodo.24668486).

**A different packing question.** [Zoltán Nagy](https://arxiv.org/pdf/2611.06937v1#page=1) answers the double-factorial part of Question 6 in the same source. For overlap $`m\ge3`$ and length $`K\ge2m+1`$ he constructs a pattern with count $`(2j-1)!!`$ for every number $j$ of prescribed occurrences. Here the issue is how long two patterns can agree before their counts first differ.

## External Lean proof of the mission goal

[Agreement through L and exact divergence at L+1](../../integrations/prove2me/missions/blitvic-kammoun-steingrimsson-packing-cutoff/goal.lean) · [Lean proof](../../integrations/mission-proofs/delayed_divergence.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Agreement through L and exact divergence at L+1](../../integrations/prove2me/missions/blitvic-kammoun-steingrimsson-packing-cutoff/goal.lean) · [@vincentmele](https://prove2.me/submissions/ddbdae77-64e4-4347-9b5f-ecbad0a268b0) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/blitvic-kammoun-steingrimsson-packing-cutoff.lean)

  For every L ≥ 2, two patterns of length 3L + 1 at shift three have identical packing counts through L occurrences and differ by the square of the Lth Catalan number at L + 1. Cinna Davis proved the delayed-divergence result. Jaaaayden contributed the Lean proof written with Claude Opus 5.6. @vincentmele adapted it for Prove2Me. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f45f1798363a3cce6d38e6bf541cadf6a6bc16fb/integrations/mission-proofs/delayed_divergence.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
