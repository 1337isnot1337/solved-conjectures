# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3948) with Claude Sonnet 5.6.

**Status: partial.** [`BanachTverberg.lean`](../../lean/Conjectures/BanachTverberg.lean) checks the universal ceiling, the supremum-norm value `1/2` and a finite-dimensional `ℓ₁` construction from the [written proof](PROOF.md). The construction attains the ceiling for even `k` under the within-class diameter convention.

## Definitions

In the written problem each of `r ≥ 1` colour classes has `k ≥ 2` points. The point `q j i` is point `i` of class `j`. A permutation `σ j` of each class sends one point to each part. The list `part q σ a` contains the points in part `a`.

The proposition `Meets q σ o ρ` says that the closed ball of radius `ρ` about `o` meets the convex hull of every part. The upper bounds work for every transversal partition. For the lower bounds the proof supplies distinct points and bounds the radius for every partition and every such ball.

In the within-class convention, `D` bounds distances between points of the same colour. In the between-class convention, `D` bounds distances between points of different colours and `r ≥ 2`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `BanachTverberg.ceiling`, `ceiling_inter` | In every real normed space the radius `(k − 1)/k · D` suffices, in both normalizations. |
| `BanachTverberg.half_upper`, `half_upper_inter` | For bounded continuous real functions on any space the radius `D/2` suffices, in both normalizations. |
| `BanachTverberg.half_lower` | For bounded continuous real functions on an infinite normal `T₁` space, there are distinct points at pairwise distance at most 2 for which every ball meeting all parts has radius at least 1. |
| `BanachTverberg.l1_lower` | For every `k ≥ 2`, including odd `k`, let `m = ⌊k/2⌋`. In `ℓ₁` on `r · binom(k, m)` coordinates, some configuration with within-class distances at most `D > 0` requires radius at least `(k − 1) D / (2(k − m))`. |
| `BanachTverberg.l1_even` | For even `k`, the same space contains a configuration where the least radius for each partition is exactly `(k − 1) D / k`. |

The supremum-norm theorems cover `ℓ∞`, as functions on a discrete `ℕ`, and `C([0,1])`. The lower bound places the sign vectors on points of the space by the Tietze extension theorem. The `ℓ₁` theorems use `PiLp 1` over a finite index.

## Not formalized

- The space `c₀`, and the embedding of the finite `ℓ₁` configuration into `ℓ₁` and `L₁([0,1])`.
- The `k`-point Jung constant for odd `k`, the upper bound and limit in Theorem 3.5 for odd `k`, and the inter-colour lower bounds in `ℓ₁`.
- The maximizing spaces `ℓ₁⁰`, `L₁⁰([0,1])` and `𝒰` of Open Problem 29.
- The attainment remarks for general `L₁` spaces.

The [sources page](SOURCES.md) records that the inter-colour value `1/2` in `ℓ∞` was proved earlier by Barabanshchikova, Ivanov and Polyanskii.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for colourful and no-dimensional Tverberg statements. The Tverberg code found concerns a different problem. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the seven theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
