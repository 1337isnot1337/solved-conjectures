# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3958) with Claude Sonnet 5.6.

[`DihedralDisplacement.lean`](../../lean/Conjectures/DihedralDisplacement.lean) checks the matching construction of Section 8 of the [written proof](PROOF.md). It is partial. The upper bound on the last exceptional length and the exceptional count are not formalized.

## Definitions

`displacement`, `cyclicRadius` (the written `G(n)`) and `dihedralRadius` (the written `H(n)`) repeat the definitions of the [mission file](../../integrations/prove2me/Definitions/Def_Prove2MeErdosLinialMoran.lean) for this problem, in the namespace `DihedralDisplacement`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `radius_eq` | Let `t ≥ 2`, `M = t(t+1)/2 - 1 + 2t` and `k ≥ M²`. For `k(k-1) ≤ n ≤ k(k-1) + 2t - 2` both radii equal `n - k`. |
| `cyclicRadius_le` | For `k ≥ 2` and `k(k-1) ≤ n`, the cyclic radius is at most `n - k`. |
| `dihedralRadius_le_cyclicRadius` | Allowing reversal never increases the radius. |

In the notation of the written theorem, `radius_eq` shows that the last exceptional length satisfies `N(k) ≥ k(k-1) + 2t - 2` for each admissible `t`. The written proof takes the largest such `t`, which is `√2 k^(1/4) + O(1)`. Lean does not check that asymptotic step.

## Not formalized

- The upper bound `N(k) ≤ k(k-1) + 2√2 k^(1/4) + O(1)` of Sections 4 to 7.
- The asymptotic form of the lower bound and the count of exceptional lengths.
- The constructions of Section 3 for small `k`, and the values of the radii outside the range above.
- The exact algorithm of Section 9.
- Neither statement of the [threshold mission](../../integrations/prove2me/missions/erdos-linial-moran-displacement-threshold) is proved.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, `research/` and the other branches of this repository for this result. The only matches were the mission definitions and theorem stubs, whose proofs are `sorry`. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. The displacement and radius definitions match the three mission definitions. The written result has had no external refereeing.
