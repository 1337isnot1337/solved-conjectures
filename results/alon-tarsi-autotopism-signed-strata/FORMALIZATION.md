# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3944) with Claude Sonnet 5.6.

**Status: partial.** [`AutotopismStrata.lean`](../../lean/Conjectures/AutotopismStrata.lean) checks the results listed below from Sections 1 to 3 of the [written proof](PROOF.md). They leave open whether the contributions of the remaining squares cancel the computed sum.

## Definitions

`sign ρ κ` is the product of the signs of the row permutations `ρ i` and the column permutations `κ j`. A quotient skeleton is a function `K i j a` giving the symbol orbit of each slot, and `entry K z` is the square on `Fin m × ℤ/d` built from `K` and the phases `z`. `Legal K z` asks that the phases of each colour in a row orbit, and their differences `z − a` in a column orbit, run once through `ℤ/d`. `colorGraph K k` joins row orbit `i` to column orbit `j` when some slot between them has colour `k`, `components K` counts the components over all colours, and `labelSum K k c` adds the labels of the slots of a component.

## Checked statements

For the sign formula, `ρ i` and `κ j` are permutations on an `n`-element set. They must satisfy `ρ (α i) (β j) = γ (ρ i j)` and `κ (β j) (α i) = γ (κ j i)`. An autotopism of a Latin square gives these identities. The row and column indices may move.

| Theorem | Statement |
| --- | --- |
| `AutotopismStrata.sign_of_even_cycles` | If the row and column permutations satisfy the two equivariance identities and every cycle of `α` and `β` is even, the sign is `(sgn α · sgn β)^(n/2)`. |
| `AutotopismStrata.exists_alternating` | If every cycle of `α` is even, there is a subset whose membership alternates under `α`. |
| `AutotopismStrata.latin_iff` | For `d ≠ 0`, the square built from `K` and `z` is Latin exactly when the lift is legal. |
| `AutotopismStrata.pow_components_dvd` | For `d ≠ 0`, the number of legal lifts is divisible by `d^components`. |
| `AutotopismStrata.labelSum_eq_zero` | For `d ≠ 0`, a legal lift forces label sum zero modulo `d` on each component of every colour. |
| `AutotopismStrata.card_lifts_two` | For `d = 2` and two slots of each colour in every row orbit and every column orbit, there are `2^components` lifts if every component has even label sum, and none otherwise. |

The proof of `card_lifts_two` solves the constraints by duality over `𝔽₂`.

## Not formalized

- That every equivariant square has the form `entry K z`.
- The explicit skeletons with `2^m` even squares.
- The [exact subclass count](PROOF.md) of Section 4.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for Alon–Tarsi, Latin squares and autotopisms. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
