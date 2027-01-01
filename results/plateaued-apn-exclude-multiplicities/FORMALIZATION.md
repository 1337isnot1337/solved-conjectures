# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [symmetry bounds](https://github.com/1337isnot1337/solved-conjectures/pull/3967) with Claude Sonnet 5.6.

[`PlateauedAPNSymmetry.lean`](../../lean/Conjectures/PlateauedAPNSymmetry.lean) proves [Theorem 2 on symmetries and small levels](extremes.md#symmetries-and-the-size-of-a-small-level). The status is partial: the other results are not formalized, and Open Problem 8.2 remains open.

## Statements

```text
theorem symmetry_bound_of_equivalence (hA : IsAPN F) (hPl : IsPlateaued F)
    (P : V n ≃ V n) (A B L : V n →ₗ[ZMod 2] V n) (p r : V n) (hP : ∀ x, P x = A x + p)
    (hF : ∀ x, F (P x) = L (F x) + (B x + r)) (hL : Function.Injective L)
    (hfix : ∀ y, L y = y → y = 0) (x : V n) {t : V n} (ht : t ≠ 0) :
    ((2 : ℚ) ^ n - 1) / (3 * (n + 1)) ≤ mu F t x
```

- `V n` is `F₂ⁿ`. `IsAPN` asks that each nonzero derivative takes every value at most twice. `IsPlateaued` asks that for each nonzero component the nonzero squared Walsh coefficients are equal.
- `mu F t x` is the number of three-element sets of inputs with sum `x` whose values sum to `F x + t`.
- `odd_dependence`: if an odd number of nonzero offsets sum to zero, their multiplicities add to at least `(2ⁿ - 1) / 3`.
- `small_offsets`: all nonzero offsets with multiplicity below `(2ⁿ - 1) / (3 (n + 1))` satisfy `dot v t = 1` for a common vector `v`. If there is such an offset, this equation defines an affine hyperplane avoiding zero.
- `symmetry_bound`: the lower bound for any injective linear symmetry of the multiplicities without nonzero fixed vectors.

With `n = 2m` the bound is the written `(Q - 1) / (3 (2m + 1))`. The statements hold for every `n`.

## Proof route

The identities of Mihaila and Thornburgh that the written proof cites are proved here from the definitions: `mu_eq` writes the multiplicity as a sum of component weights, and `sum_weight` computes their total from the fourth Walsh moment. A nontrivial odd dependence in the orbit of an offset is obtained from the invertibility of `L + 1` on the span of the orbit.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, the other branches and upstream pull requests. We found no Lean for this theorem. `DobbertinExcludeMultiplicities.lean` treats one family of maps and `APNInverseDistance` a different question.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
