# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [this formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3987) with Claude Sonnet 5.6.

**Status: partial.** [`IlluminationPlanar.lean`](../../lean/Conjectures/IlluminationPlanar.lean) checks the [product theorem](PROOF.md) for one planar factor: the lower bounds for arbitrary convex bodies and the exact value for smooth ones.

## Model

A `Body` is a compact convex set with nonempty interior in a real normed space. `Lights K x v` says that some positive step from `x` along `v` enters the interior, and `Illuminates K D` that every boundary point is lit by a vector of the finite set `D`. A body is `Smooth` when two nonzero supporting functionals at a boundary point are positive multiples of each other. The product carries the product norm. The theorems below use this norm.

## Checked statements

Write `d` for the dimension of the first factor, which is at least one. The second body lies in a real normed space of dimension two.

| Theorem | Statement |
| --- | --- |
| `IlluminationPlanar.planar_lower` | Every illumination of `A × B` has at least `2d+3` directions. |
| `IlluminationPlanar.planar_lower_odd` | If `d` is odd it has at least `2d+4`. |
| `IlluminationPlanar.illumination_smooth_planar` | For smooth `A` and `B`, the least size is `2d+3` for even `d` and `2d+4` for odd `d`. |
| `IlluminationPlanar.card_prod_ge` | Antipodal slicing: if `B` needs `m` directions, every finite set of at least `d-1` directions illuminating `A × B` has at least `2m+d-1` members. The second factor need not be planar for this argument. |

## Not formalized

- Several planar factors, including the angle-doubling construction and the value `(d+2)·2ʳ−1`.
- Factors with uniformly narrow normal cones, and parallelotope factors.
- The [cubical projection theorem](CUBICAL-PROJECTIONS.md) and the [fractional product rates](FRACTIONAL-PRODUCT-RATES.md).

## Existing Lean search

On 1 January 2027 we searched the shared `lean` package on `main` and `research`, and Mathlib at the pinned revision, for illumination numbers. No formalization was found. The module uses Mathlib and new code only.

## Checks

The module builds without warnings. The shared audit registers `planar_lower_odd` and `illumination_smooth_planar`. The verification checks all declarations against the permitted axioms (`propext`, `Classical.choice` and `Quot.sound`) and replays the module in the stock kernel. No independent review of the statements has been made.
