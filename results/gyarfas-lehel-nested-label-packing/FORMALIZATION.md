# Lean formalization

[`NestedLabelPacking.lean`](../../lean/Conjectures/NestedLabelPacking.lean) checks the recognition theorem of the [written proof](PROOF.md) and two of its consequences. It is partial, and it does not settle the Gyárfás–Lehel conjecture.

## Definitions

A `Profile n a` records, for each order `i` from 2 to `n` and each difference `d` below `i`, the smaller end `a i d` of the edge of that difference: the longest starts at 0 and the intervals are nested. `tree a i` is the graph on `0, …, i − 1` with those edges. `Packs n a s` says that translating the tree of order `i` by `s i` keeps it inside `0, …, n − 1` and that no edge of the complete graph is used twice. `bit a i j` is the comparison bit `a(i,j−1) − a(i,j)`, and `reflect x a` reflects the rows chosen by `x`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `NestedLabelPacking.Profile.isTree` | Every row of a profile is a tree on `i` vertices. |
| `NestedLabelPacking.Profile.packs_iff` | Translations packing the trees exist exactly when the tournament of comparison bits is transitive. |
| `NestedLabelPacking.Profile.packs_reflect_iff` | With reflections `x`, they exist exactly when `x` solves the parity equation of every triple `j < k < i` whose two bits differ. |
| `NestedLabelPacking.Packs.covers` | A packing uses every edge of the complete graph. |
| `NestedLabelPacking.Profile.paths_iff` | When the words of all trees of order below `n` alternate, as those of paths do, a choice of reflections and translations exists exactly when the word of the largest tree alternates before its final constant run. |
| `NestedLabelPacking.Profile.obstruction` | The bits `(0, 1)` of row 4 and `(0, 0, 1)` of row 5 rule out every choice, for all `n ≥ 5`. |

## Not formalized

- The correspondence between profiles and caterpillars, so the identification of the last word condition with brooms is not checked. `paths_iff` is stated on the words.
- The polynomial running time.
- The second formulation with both directions of each spine, and the example on orders 7 and 8 which defeats it.
- The [double brooms, spiders and rooted switches](LARGEST-DOUBLE-BROOMS-AND-SPIDERS.md).

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for Gyárfás, tree packing and graceful labellings. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the six theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3940) with Claude.
