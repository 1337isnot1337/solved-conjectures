# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [this formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3990) with Claude Sonnet 5.6.

**Status: partial.** [`HallObstruction.lean`](../../lean/Conjectures/HallObstruction.lean) checks the [Hall obstruction](hall-bound.md): the sharp distance to matrices without a perfect matching, and the resulting strict upper bound on the radius. The [entry theorem](limit/entries.md), which gives the lower bound, is not formalized.

## Model

`LineSumsOne A` says every row and column of the real matrix `A` sums to one. `distSq A` is the squared Frobenius distance to the matrix with every entry `1/n`. `Obstructed A` says every permutation meets a zero entry. `radiusSq n = 1 + n/(a·b)`, where `a = ⌊(n−1)/2⌋` and `b = n−1−a`.

## Checked statements

For `n ≥ 3`.

| Theorem | Statement |
| --- | --- |
| `HallObstruction.radiusSq_le_distSq` | An obstructed matrix with unit line sums has `distSq ≥ radiusSq n`. |
| `HallObstruction.exists_obstructed` | Some such matrix attains it. |
| `HallObstruction.exists_small_permanent` | Some matrix with unit line sums and `distSq < radiusSq n` has permanent below `n!/nⁿ`. |
| `HallObstruction.radius_lt` | If every matrix with unit line sums within squared distance `r²` has permanent at least `n!/nⁿ`, then `r² < radiusSq n`. |

`radiusSq_odd` and `radiusSq_even` show that `radiusSq n` is `((n+1)/(n−1))²` for odd `n` and `(n+2)/(n−2)` for even `n`.

## Not formalized

- The [entry-bounded lower bound](limit/README.md) and its rational certificate.
- The asymptotics of the permanent inside the closest segment.
- The [signed rank-two theorem](signed_rank_two_unit_ball.md) and the [diffuse-limit results](hilbert_schmidt_limit.md).

## Existing Lean search

On 1 January 2027 we searched the shared `lean` package on `main` and `research`, and Mathlib at the pinned revision, for this obstruction. Mathlib supplies Hall's marriage theorem and the matrix permanent. No formalization of the distance bound was found.

## Checks

The module builds without warnings. The two registered theorems are `radiusSq_le_distSq` and `exists_small_permanent`. The six statements above passed stock-kernel replay with only `propext`, `Classical.choice` and `Quot.sound` allowed. No independent review of the statements has been made.
