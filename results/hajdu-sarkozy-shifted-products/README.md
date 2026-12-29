# Hajdu–Sárközy’s shifted-product total primitivity conjecture

**Proved in the full exponent range.** For any two exponents greater than one, the shifted values of the product of the two powers cannot be written as a nontrivial product of two sets, even after finite changes. In particular this handles the previously unresolved coprime exponents.

**Lean verification is complete for the original all-exponent conjecture, the full summable-family theorem, and the two-variable nonzero-shift perturbation theorem.** The actual real-threshold counts, positive retained-count limsup, arbitrary nontrivial positive-integer factors, and every finite modification are included. The optional observation about more than two variables is not separately formalized.

The proof works more generally for a summable union of scaled shifted-power sets. The finite colors permit a thin-rectangle edge bound, and the remaining colors have arbitrarily small density at the smaller exponent’s scale.

**Subsequent generalization.** [Boyang Hu and Chi Hoi Yip, Theorem 1.4 and Corollary 1.5](https://arxiv.org/html/2612.34858v1#S1.Thmtheorem4), treat a summable family of coefficients and a fixed nonzero shift. They exclude even finite unions of nontrivial product sets. With exponent $`k`$, the assumption of $`o(X^{1/k})`$ points outside the target forces the entire union to have that size. This contradicts the positive upper limit for retained points used here. The corollary treats shifted monomials in any finite number of variables.

- [Complete proof and stronger theorem](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Exact Lean scope and reproduction](FORMALIZATION.md)
- [Independent Lean statement and proof review](LEAN_REVIEW.md)
- [Original-conjecture Lean endpoint](../../lean/Conjectures/HajduSarkozyProducts.lean)
- [Full summable-family Lean theorem](../../lean/Conjectures/HajduSarkozyProductsFamily.lean)
- [Complete proof verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-products/verification/receipt.json)
- [Publication registration and source binding](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-products/verification/publication-binding.json)
- [Discovery issue #418](https://github.com/1337isnot1337/solved-conjectures/issues/418)

## Prove2Me submissions

- [Every exponent pair in the conjecture](../../integrations/prove2me/missions/hajdu-sarkozy-shifted-products/goal.lean) · [Lean port](../../integrations/mission-proofs/live/hajdu-sarkozy-shifted-products.lean) · [@vincentmele](https://prove2.me/submissions/735ec670-66e5-45a6-9e22-93fb1cf263cd) · 2026-12-20. Cinna Davis recorded the proof, using Gyarmati’s crossed-products method, earlier Hajdu–Sárközy cases and C. H. Yip’s graph and geometric-bin methods. @vincentmele ported the repository’s Lean proof. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/HajduSarkozyProducts.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
