# Lean formalization

[`PartialOvoidStrictness.lean`](../../lean/Conjectures/PartialOvoidStrictness.lean) proves the [strictness theorem](tallini-strict.md): for odd `q ≥ 5` a partial ovoid of `W(3,q)` has at most `q² - q` points. The status is partial, since the other results in this folder are not formalized.

## Statement

```text
theorem ovoidNumber_le (odd : Odd (Fintype.card F)) (five : 5 ≤ Fintype.card F) :
    ovoidNumber F ≤ Fintype.card F ^ 2 - Fintype.card F
```

`F` is any finite field. `ovoidNumber F` is the existing definition in [`UnitriangularCliques/Ovoid.lean`](../../lean/Conjectures/UnitriangularCliques/Ovoid.lean): the largest set of points of projective three-space that are pairwise nonorthogonal for the standard alternating form.

## Steps

| Theorem | Statement |
| --- | --- |
| `nucleus` | Among `q + 2` points of a plane of odd order, at most two lie on no line through two further points. |
| `plane_count` | `q + 1` points seen from a further point on distinct lines have at least `q / 3` collinear triples. |
| `line_bound` | A line with `k ≥ 2` points of a partial ovoid of size `n` satisfies `n + qk ≤ (q + 1)²`. |
| `exists_trisecant` | A maximal partial ovoid with more than `q² - q` points has a line with three of them. |

The last step is the projection count of the written proof, in coordinates adapted to the trisecant. The written proof places the other points by plane sections; the Lean proof counts them and concludes that the map to pairs of directions is a bijection.

## Not formalized

- The consequences for the non-commuting structure and for Conjecture 10.5, which also need the value at even orders.
- The [larger gap](linear-gap.md), the [superlinear](global-gap.md) and [sharper](density.md) deficiency bounds and the constructions. A separate deficiency bound of order `q^(9/8)` for large odd `q` is in `UnitriangularCliques/OddBound.lean`.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, both permanent branches, Mathlib and upstream issues and pull requests. We found no Lean for this bound.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean formalization with Claude.
