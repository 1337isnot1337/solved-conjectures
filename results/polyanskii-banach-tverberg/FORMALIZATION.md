# Lean formalization

[`BanachTverberg.lean`](../../lean/Conjectures/BanachTverberg.lean) checks the supremum-norm value `1/2`, the universal ceiling and the even-`k` value in finite-dimensional `ℓ₁` from the [written proof](PROOF.md). It is partial.

## Definitions

`q j i` is point `i` of colour class `j`. A transversal partition is a family `σ` of permutations, and `part q σ a` lists the points of part `a`. `Meets q σ o ρ` says that the closed ball of radius `ρ` about `o` meets the convex hull of every part. A bound `R(X, k, r) ≤ c` is stated as: for colour classes of diameter at most `D`, every `σ` has a ball of radius `c D`. A lower bound is stated by colour classes for which every ball meeting all parts has radius at least `c D`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `BanachTverberg.ceiling`, `ceiling_inter` | In every real normed space the radius `(k − 1)/k · D` suffices, in both normalizations. |
| `BanachTverberg.half_upper`, `half_upper_inter` | For bounded continuous real functions on any space the radius `D/2` suffices, in both normalizations. |
| `BanachTverberg.half_lower` | On every infinite normal `T₁` space the radius `D/2` is needed, with `D = 2`. |
| `BanachTverberg.l1_lower` | In a finite-dimensional `ℓ₁` space the radius `(k − 1)/(2(k − ⌊k/2⌋)) · D` is needed. |
| `BanachTverberg.l1_even` | For even `k` the constant there is exactly `(k − 1)/k`. |

The supremum-norm theorems cover `ℓ∞`, as functions on a discrete `ℕ`, and `C([0,1])`. The lower bound places the sign vectors on points of the space by the Tietze extension theorem. The `ℓ₁` theorems use `PiLp 1` over a finite index.

## Not formalized

- The space `c₀`, and the embedding of the finite `ℓ₁` configuration into `ℓ₁` and `L₁([0,1])`.
- The `k`-point Jung constant for odd `k`, the bounds and limit for odd `k`, and the inter-colour lower bounds in `ℓ₁`.
- The maximizing spaces `ℓ₁⁰`, `L₁⁰([0,1])` and `𝒰` of Open Problem 29.
- The attainment remarks for general `L₁` spaces.

The [sources page](SOURCES.md) records that the inter-colour value `1/2` in `ℓ∞` was proved earlier by Barabanshchikova, Ivanov and Polyanskii.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for colourful and no-dimensional Tverberg statements. The Tverberg code found concerns a different problem. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the seven theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3948) with Claude.
