# Publication audit — 2026-11-24

**Mathematical review: pass for the exact stated scope.**

Re-read the original publisher page 1649, including equations (13)–(14) and the preceding theorem. Its genus condition is absent from the conjecture. The fixed admissible polynomial is monic and even with positive even coefficients; its Newton sums give s₂=s₄=−2 and odd sums zero. The product expands as exp(−4x⁴) exp(12x²t²) exp(2t⁴), giving nonnegative coefficients for every real x and every index. Compact convergence of real-rooted polynomials preserves the nonnegative coefficients of P(it)P(−it), but the proposed function yields exp(−2t⁴), with a negative fourth coefficient. No assumptions on RH or numerical computation enter. The issue's three prior independent reviews agree. Fresh exact-title and conjecture searches retrieved the primary statement and related results, not a prior exact resolution; this is not a guarantee of priority.

Source: Csordas–Vishnyakova, *The generalized Laguerre inequalities and functions in the Laguerre–Pólya class*, [DOI 10.2478/s11533-013-0269-x](https://doi.org/10.2478/s11533-013-0269-x), Conjecture 3.6, printed p. 1649.

## Scope re-check, 29 November 2026

Re-read against the open-access publisher PDF. The abstract gives the paper's aim: Laguerre-type sufficient conditions for membership in the Laguerre–Pólya class “do not require the a priori assumptions about the order and type of φ(x).” Theorem 2.3 and Theorem 3.2 prove this for the generalized real and the complex Laguerre inequalities. Conjecture 3.6 is Theorem 3.5, Cardon's criterion, with only the genus hypothesis deleted, and the authors introduce it as expected to follow from modifications of their techniques. The omission is therefore intended, and the counterexample answers the question the authors posed. For p(z)=1+z² the test coefficients reduce to the generalized real Laguerre expressions, so the conjecture holds there by Theorem 2.3. No mathematical change was needed.

Research provenance: [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/rh-transfer/csordas-vishnyakova.md), original blob `65f9e2d5b7f5b18a7c1a081848f42c2d86d6b705`; [issue #132](https://github.com/1337isnot1337/solved-conjectures/issues/132). Earlier review receipts remain in the source note or companion audit. The later [Lean verification record](FORMALIZATION.md) gives the checked scope. The reviews here are internal.
