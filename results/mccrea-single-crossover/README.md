# McCrea's conjecture

For every integer $`k\ge3`$, there is exactly one transition density between $`2^{-k-1}`$ and $`1/(4k)`$ in the comparison of the two fixed-perimeter Franklin statistics. For each fixed density below the transition, the multiplicity statistic eventually has more partitions; above it, the divisibility statistic eventually has more. The proof covers the full interval and every allowed modulus.

This proves Conjecture 9.2 of Marcus McCrea, *Fixed-Perimeter Franklin Statistics and an Eventual Inequality*, [arXiv:2609.12005v2](https://arxiv.org/abs/2609.12005v2), 5 November 2026, Section 9. The [full source PDF](https://arxiv.cnoctave.top/pdf/2609.12005) distinguishes this conjecture from the earlier fixed-number theorem.

Positive generating-function factorizations give exact local coefficient asymptotics when the marked count is $`\lfloor xn\rfloor`$. The two strictly concave growth exponents attain the same maximum at different means. Between those means, one decreases and the other increases, so their difference has a unique zero. The sign of that difference gives the eventual strict inequalities.

- [Complete proof](PROOF.md)
- [Source and priority audit](NOVELTY.md)
- [Independent mathematical review](REVIEW.md)
- [Exact diagnostic checks](verify.py)
- [Issue 168](https://github.com/1337isnot1337/solved-conjectures/issues/168)

Run from the repository root:

```bash
python3 results/mccrea-single-crossover/verify.py
```

The standard-library verifier enumerates profile words directly, compares the two statistics with both generating-function forms, and checks the exact saddlepoint means. These are finite consistency checks; the written Fourier and concavity arguments prove the unrestricted result.

The complete proof passed independent internal review. No prior crossover resolution was found in the documented search. No statement at the transition, outside the specified density interval, or about a uniform finite-perimeter threshold is claimed.

**Lean status:** full. [`McCreaSingleCrossover.lean`](../../lean/Conjectures/McCreaSingleCrossover.lean) proves the conjecture for every $`k\ge3`$ and every permitted density, with only the standard axioms and no assumed theorem. It compares exponential growth rates and does not prove the sharper coefficient asymptotics of the written proof. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [Unique linear-density threshold at every modulus at least three](../../integrations/prove2me/missions/mccrea-single-crossover/goal.lean) · [@vincentmele](https://prove2.me/submissions/07ab0cae-acf6-4e10-8fca-82a910359272) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/mccrea-single-crossover-07ab0cae.lean)

  For each k ≥ 3 there is a unique crossover c between 2^(−k−1) and 1/(4k). At any fixed density x in that interval, the perimeter-n multiplicity count at floor(xn) is eventually larger than the divisibility count for x < c and smaller for x > c. @FarzanAhmedHossain formalized the proof of Marcus McCrea’s Conjecture 9.2 in Cinna Davis’s project with Claude Opus 5.6. @vincentmele ported it to Prove2Me and explicitly rewrote both counts to the repository definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7a5255d7513b35794af0a53f3f0dc3c745f79a13/lean/Conjectures/McCreaSingleCrossover.lean)

- [Unique linear-density threshold at every modulus at least three](../../integrations/prove2me/missions/mccrea-single-crossover/goal.lean) · [@vincentmele](https://prove2.me/submissions/b38e7c2a-a7f7-4528-afc4-2490a42b67d2) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/mccrea-single-crossover-b38e7c2a.lean)

  For each k ≥ 3 there is a unique crossover c between 2^(−k−1) and 1/(4k). At any fixed density x in that interval, the perimeter-n multiplicity count at floor(xn) is eventually larger than the divisibility count for x < c and smaller for x > c. @FarzanAhmedHossain formalized the proof of Marcus McCrea’s Conjecture 9.2 in Cinna Davis’s project with Claude Opus 5.6. @vincentmele ported it to Prove2Me using the definitional equality of the two sets of counts. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7a5255d7513b35794af0a53f3f0dc3c745f79a13/lean/Conjectures/McCreaSingleCrossover.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
