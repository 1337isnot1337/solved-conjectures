# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3940) with Claude Sonnet 5.6.

**Status: partial.** [`NestedLabelPacking.lean`](../../lean/Conjectures/NestedLabelPacking.lean) checks the recognition theorem of the [written proof](PROOF.md) and two of its consequences. The test concerns the supplied nested labels. The unrestricted Gyárfás–Lehel conjecture remains open.

## Definitions

For each order `i` from 2 to `n` and each difference `1 ≤ d < i`, a `Profile n a` gives the smaller endpoint `a i d` of the edge with that difference. The longest edge starts at 0. When the difference decreases by one, the smaller endpoint stays fixed or increases by one. These nested intervals give the edges of `tree a i` on `0, …, i − 1`.

`Packs n a s` requires that each translated interval of labels fit inside `0, …, n − 1` and that no two translated edges coincide. For `2 ≤ j < i ≤ n`, write `b(i,j)` for the bit `a(i,j−1) − a(i,j)`. A 1 puts row `j` before row `i` in the comparison tournament. Reflecting row `i` complements every bit of that row.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `NestedLabelPacking.Profile.isTree` | Every row of a profile is a tree on `i` vertices. |
| `NestedLabelPacking.Profile.packs_iff` | Translations packing the trees exist exactly when the tournament of comparison bits is transitive. |
| `NestedLabelPacking.Profile.packs_reflect_iff` | For fixed reflection bits `x`, translations exist exactly when `x(i) XOR x(k) = b(i,j) XOR b(k,j)` for every `2 ≤ j < k < i ≤ n` with `b(i,j) ≠ b(i,k)`. |
| `NestedLabelPacking.Packs.covers` | A packing uses every edge of the complete graph. |
| `NestedLabelPacking.Profile.paths_iff` | Suppose each smaller row has alternating bits. A packing by reflections and translations exists exactly when the largest word alternates before its final constant run. |
| `NestedLabelPacking.Profile.obstruction` | For `n ≥ 5`, row 4 with bits `(0, 1)` and row 5 with bits `(0, 0, 1)` rule out these reflections and translations. Other labellings may still pack. |

In `paths_iff`, Lean tests positions `j` that have a later, different bit. These are exactly the positions before the last constant run. The theorem requires `b(n,j) XOR (j mod 2)` to be constant on those positions. The condition holds automatically if there are fewer than two of them.

## Not formalized

- The correspondence between profiles and caterpillars, so the identification of the last word condition with brooms is not checked. `paths_iff` is stated on the words.
- The polynomial running time.
- The second formulation with both directions of each spine, and the example on orders 7 and 8 which defeats it.
- The [double brooms, spiders and rooted switches](LARGEST-DOUBLE-BROOMS-AND-SPIDERS.md).

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for Gyárfás, tree packing and graceful labellings. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the six theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
