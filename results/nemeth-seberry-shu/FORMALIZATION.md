# Lean verification of the Németh–Seberry–Shu disproof

Lean proves both that $V(p)/p\to\infty$ along the primes and that $V(p)\ge cp^2$ for an absolute $c>0$ and all sufficiently large primes. Here $V(p)$ counts distinct values of Mathlib's `Matrix.permanent` over every binary circulant of order $p$. [Lean source](../../lean/Conjectures/NemethSeberryShu.lean) · [Original conjecture, p. 171](https://documents.uow.edu.au/~jennie/WEBPDF/071_1979.pdf#page=1).

| Lean theorem in namespace `NemethSeberryShu` | Statement |
| --- | --- |
| `tendsto_permanentCount_div_prime` | The ratio tends to infinity along prime orders. |
| `no_eventual_linear_bound` | The conjectured eventual linear upper bound is false. |
| `quadratic_lower_bound` | There are absolute constants $c>0$ and $N$ such that $V(p)\ge cp^2$ for every prime $p\ge N$. |
| `nearFull_permanent_families` | Each near-full row sum has at least $\lfloor p/W\rfloor$ pairwise distinct permanents for a fixed positive integer $W$ and all sufficiently large primes. |

The [proof](PROOF.md) derives the permanent estimate within Lean on the interval $1-1/8192\le k/p\le1-1/16384$. It evaluates the pairing contribution using the exact Fourier modes, bounds the remaining terms by $O(1/p)$, and uses single-element exchanges to obtain linearly many distinct values at each of linearly many row sums. The prime-order congruence then keeps the row counts disjoint. The [original written disproof](../../docs/nss/original-disproof.md) cites the McCullagh–Divoux–Wang asymptotic on a different interval. The [written quadratic refinement](../../docs/nss/quadratic-refinement.md) gives the additional per-row bound for all $p/3\le k\le2p/3$.

OpenAI Codex and Cinna Davis are credited with the original disproof. Evi Németh, Jennifer Seberry and Michael Shu posed the conjecture. The modular congruence is the binary case of Brualdi and Newman's Theorem 3.2. An independent review checked the near-full argument against the original prime-order counting statement, the hypotheses of the uniform estimate, and the two asymptotic endpoints. [Congruence source](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p159_A1b.pdf) · [Earlier external review by Yair Lavi](https://yair-lavi.com/mincs-list/conjecture-27/index.html).

## Circulant paths and centered coefficients

Ricardo Pinho formalized a Fourier bound for entries of products of centered circulant matrices and their transposes, and a factorially weighted bound for the coefficients of a centered product polynomial. These lemmas support the [dense-row refinement](../../docs/nss/quadratic-refinement.md). They are used in the complete middle-density proof below.

The pinned build, all-owned axiom audit, and stock-kernel replay passed for both import closures. [Path receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/rook-path/receipt.json) · [Path audit](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/rook-path/TargetAudit.lean) · [Coefficient receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/weighted-coefficients/receipt.json) · [Coefficient audit](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/weighted-coefficients/TargetAudit.lean).

## Middle-density rook bounds

Ricardo Pinho formalized the factorial weights, the pairing series and its second moment, and the high-degree tail for the middle-density refinement of OpenAI Codex and Cinna Davis. Lean also splits a centered rook coefficient into pairings and cores, bounds the low-degree scalar sum, and reconstructs numbered cycle orders from their block data. This checkpoint reduced the weighted count to a cardinality bound on numbered cores. The pinned Lean build and stock-kernel replay covered all 33 modules in the import closure. The audit checked 891 declarations and required 16 named endpoints. [Combined imports](../../lean/Conjectures/NemethSeberryShuMiddleRookBounds.lean) · [Verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/middle-rook-bounds/receipt.json) · [Runnable audit](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/middle-rook-bounds/TargetAudit.lean).

## Middle-density per-row theorem

Ricardo Pinho’s [completed formalization](../../lean/Conjectures/NemethSeberryShuCoreInjection.lean) of the refinement by OpenAI Codex and Cinna Davis constructs a numbered-core encoding and proves it injective. The resulting cardinality inequality discharges the weighted core estimate. The finite rook argument then gives the inverse-prime quantitative log-permanent estimate for supports with centered Fourier modulus at most one half. The verified profile construction provides the required supports for the per-row theorem.

The unconditional theorem `dense_permanent_families` supplies a fixed positive integer `W` and a prime-order threshold. For every prime order `p` at or above that threshold, each integer row sum `k` with `p ≤ 3k` and `3k ≤ 2p` gives at least `p / W` distinct integer permanent values, where division rounds down. [Source theorem](../../lean/Conjectures/NemethSeberryShuCoreInjection.lean) · [Pinho’s integration](https://github.com/rpinho/solved-conjectures/tree/f3b5e8cc3f65706b3e506319764c7d8be48188c8) · [Tracking issue #1191](https://github.com/1337isnot1337/solved-conjectures/issues/1191).

The scoped run rebuilt all 49 modules with warnings as errors, audited 1,518 owned declarations and replayed the complete closure in the stock Lean 4.35.0 kernel. The four named audit endpoints use only `propext`, `Classical.choice` and `Quot.sound`. [Source-hashed receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/middle-density/receipt.json) · [Runnable audit](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/middle-density/TargetAudit.lean).

## Verification

The pinned target checks rebuild the full 32-module local closure, audit all 667 owned declarations, including 243 private declarations, and replay the closure with the stock Lean kernel. The receipt requires 29 named endpoints. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Full verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/full/receipt.json) · [Runnable audit source](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/full/TargetAudit.lean).

Run from the repository root with the pinned Mathlib cache installed. This command requires the same 29 endpoints as the committed receipt.

```bash
python3 scripts/verify_lean_target.py \
  --root Conjectures.NemethSeberryShu \
  --per-module-replay \
  --require NemethSeberryShu.permanent_modEq_card \
  --require NemethSeberryShu.row_family_count \
  --require NemethSeberryShu.exact_row_fourier_sampling_of_admissible \
  --require NemethSeberryShu.centeredCirculant_det \
  --require NemethSeberryShu.centeredFourier_parseval \
  --require NemethSeberryShu.uniform_logDeterminant_profile_of_admissible \
  --require NemethSeberryShu.normalized_permanent_eq_gamma_integral \
  --require NemethSeberryShu.normalized_permanent_eq_sum_rookCoefficient \
  --require NemethSeberryShu.injective_rook_sum_eq_contractions \
  --require NemethSeberryShu.rookContraction_eq_zero_of_left_fixed \
  --require NemethSeberryShu.rookContraction_eq_zero_of_right_fixed \
  --require NemethSeberryShu.normalized_rook_tail_le \
  --require NemethSeberryShu.rookDerangementsByCycles_pair_card_div_le \
  --require NemethSeberryShu.abs_rookContraction_le \
  --require NemethSeberryShu.abs_rookCoefficient_sub_pairing_le \
  --require NemethSeberryShu.abs_pairingRookCoefficient_le \
  --require NemethSeberryShu.pairingRookCoefficient_even \
  --require NemethSeberryShu.pairingRookCoefficient_odd \
  --require NemethSeberryShu.hasSum_pairingRookCoefficient \
  --require NemethSeberryShu.normalized_permanent_sub_pairing_tsum_le \
  --require NemethSeberryShu.logDeterminantCorrection_dense_exchange_bound \
  --require NemethSeberryShu.exchange_distinct_values_nat_div \
  --require NemethSeberryShu.nearFull_permanentDeterminant_rate \
  --require NemethSeberryShu.nearFull_permanent_families \
  --require NemethSeberryShu.nearFull_permanent_count \
  --require NemethSeberryShu.quadratic_lower_bound \
  --require NemethSeberryShu.eventually_superlinear \
  --require NemethSeberryShu.tendsto_permanentCount_div_prime \
  --require NemethSeberryShu.no_eventual_linear_bound \
  --out /tmp/nemeth-seberry-shu-lean
```

The earlier scoped [counting receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/counting/receipt.json) and [spectral receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/nemeth-seberry-shu/verification/spectral/receipt.json) record the [25 November checkpoint](https://github.com/1337isnot1337/solved-conjectures/tree/69a8cd0aaeb7de8eada373f9e24c19120e84df3c/results/nemeth-seberry-shu).
