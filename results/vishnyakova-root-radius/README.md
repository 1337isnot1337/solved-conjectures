# Vishnyakova's conjecture

An ordinary proof of the full outer-radius conjecture, including its weighted formulation. Internally reviewed on 21 November 2026; not externally peer reviewed. The documented priority search found no earlier full resolution and records earlier partial results and access limits.

For $`\beta>0`$, define $`L_\beta`$ by sending $`z^{\underline{k}}/(\beta)_k`$ to $`w^k`$. If a real polynomial $`P`$ has degree $`n`$ and every root of $`L_\beta(P)`$ belongs to $`[-1,0]`$, then every root $`z`$ of $`P`$ satisfies

```math
\left|z+\frac\beta2\right|\le n-1+\frac\beta2.
```

Hence the largest possible root modulus in this class is exactly $`n-1+\beta`$, attained by $`(z+\beta)_n`$. At $`\beta=1`$, this proves the original conjecture for polynomials whose samples at nonnegative integers form a totally positive sequence. The original and weighted statements are one conjecture family.

The proof extends an earlier equal-parameter tridiagonal argument to complex upper-half-plane parameters, then uses Grace–Walsh–Szegő polarization and Hurwitz's theorem to handle arbitrary independent parameters. The real-root bounds follow from positivity and reflection.

- [Complete proof](PROOF.md).
- [Source and priority audit](SOURCE_AUDIT.md).
- [Analysis review](ANALYSIS_REVIEW.md) and [root review](ROOT_REVIEW.md).
- [Exact algebra verifier](verify.py): run `python verify.py`; all 73 checks pass.
- [GitHub investigation](https://github.com/1337isnot1337/solved-conjectures/issues/182).

The original source is Anna Vishnyakova, *Polynomials interpolated totally positive sequences*, arXiv:2607.06207v1, Open Problem 6.2. The weighted source is her *Polynomially Deformed Normalized Pochhammer Sequences Having Generating Functions With Only Real Non-positive Zeros*, arXiv:2608.03723v1, Open Problem 7.2. Full source links and exact scope are in the audit.

**Related work on shifts.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P007288/v/1/paper.pdf#page=1) distinguishes this inverse-transform radius from the problem of finding the admissible shifts for the forward transform. [Theorems 1–3](https://worldresearchstate.com/research/papers/WRS-P007288/v/1/paper.pdf#page=2) treat the full quartic interval and the limiting radii for even powers. The disk bound here gives a necessary condition in that setting.

## Lean verification

Lean verifies both the original sampled-sequence theorem and the weighted
transform-class theorem for every positive degree and positive weight.
The original class uses every finite ordered minor of the infinite Toeplitz
matrix of the actual polynomial samples. Lean derives the transform condition
from these minors, including initial zero samples.

The proof establishes the centered disks and the exact greatest root moduli.
For the original class, the disk has center `-1/2` and radius `n-1/2`.
The radius `n` is attained by a polynomial with samples `choose(k+n,n)`.
Every finite ordered Toeplitz minor of this extremizer is proved nonnegative.

The formal proof constructs the actual normalized falling-factorial transform.
It proves its inverse and degree identity, polarization through polar
derivatives, and the recurrence vector for the tridiagonal argument.

All 17 modules passed strict source checks, the complete declaration and axiom
audit, and independent stock-kernel replay. The audit covers 439 declarations,
including 387 theorem declarations and 172 private declarations.
All 66 required endpoints passed. See the
[verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-vishnyakova-20261121/complete-receipt.json),
[original theorem](../../lean/Conjectures/VishnyakovaOriginal.lean), and
[weighted theorem](../../lean/Conjectures/VishnyakovaTransform.lean).
The 21 November receipt covers these modules and endpoints. It records no result for the combined repository check.

## Prove2Me submissions

- [Uniform sharpened disk for every weight and degree](../../integrations/prove2me/missions/vishnyakova-root-radius/goal.lean) · [Lean port](../../integrations/mission-proofs/live/vishnyakova-root-radius.lean) · [@vincentmele](https://prove2.me/submissions/35b4ae38-be38-4593-84e5-24f5ff12d0b7) · 2026-12-20. The repository’s argument extends the equal-parameter tridiagonal argument in the 10m-u interpolation report. @vincentmele ported the Lean proof and identified the interpolation and coefficient-pairing definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/VishnyakovaDisk.lean)

**Supporting statements**

- [Attainment of the maximum unshifted root modulus](../../integrations/prove2me/missions/vishnyakova-root-radius/sharp-radius.lean) · [@kaiyue](https://prove2.me/submissions/e77fcdf5-804a-4aa9-828c-841536609180) · 2026-12-14 · [Lean proof](../../integrations/mission-proofs/live/side/vishnyakova-root-radius/sharp-radius.lean)

  For every degree n ≥ 1 and real weight b > 0, taking all n interpolation parameters equal to 1 yields the root −(n−1+b), establishing attainment of the claimed radius without proving the universal disk bound. @kaiyue formalized the sharpness witness in Cinna Davis’s weighted radius proof using the finite Chu–Vandermonde identity. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/21ea77089d0b0d0001acf03c890e641965f56289/results/vishnyakova-root-radius/PROOF.md) · [Full radius theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7aaa11001ae4d0bfcfb64f63794f5a116914d011/lean/Conjectures/VishnyakovaExtremal.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
