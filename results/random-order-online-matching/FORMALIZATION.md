# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [this formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3986) with Claude Sonnet 5.6.

**Status: partial.** [`NestedHiddenPolicy.lean`](../../lean/Conjectures/NestedHiddenPolicy.lean) checks the [optimal policy for nested hidden sets](policy.md). The [0.8169 bound](README.md) is not formalized.

## Model

Labels form a finite type `A`. A hidden assignment gives each label a natural-number type, and `T` is the set of possible assignments. It is assumed closed under relabelling, as the assignments with prescribed multiplicities are. Each assignment starts with weight one. For nonempty `T`, dividing totals by its cardinality gives the uniform-prior expectation. A `Request` names a pool `j`, containing the labels of type at most `j`, and a function `μ`: each particular set of `m` labels inside the pool is shown with chance `μ m`. `Proper T rs` says these chances are nonnegative and sum to one on every assignment. For fixed pool sizes, uniform sampling with or without replacement gives examples when the draws are defined. With replacement, only the set of distinct labels is observed.

`play T π rs h F w` is the expected number of matches of a policy `π` that sees all earlier neighbour sets and the present one, without normalising by the total weight. An illegal choice counts as a pass. Each cap starts at `k`. When a neighbour appears in pool `j`, its cap becomes the minimum of its previous cap and `j`. The greedy rule matches a free neighbour with largest updated cap if one exists.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `NestedHiddenPolicy.greedy_optimal` | Under the symmetry and `Proper` assumptions above, if `k` bounds every type, greedy attains at least the match total of any deterministic history-dependent policy from the initial state. |
| `NestedHiddenPolicy.play_le_value` | For proper requests, any history, any free set and any assignment weights, no policy exceeds the Bellman value. |
| `NestedHiddenPolicy.simulate` | Suppose every assignment of nonzero weight gives one label type at most `i` and another a fixed type `s > i`. For proper requests, keeping the first label free gives at least as much continuation value as keeping the second, all other free labels being the same. |

At a reachable state, the comparison in `NestedHiddenPolicy.optimal_and_compare` applies in both directions to two free labels with equal caps. Removing either gives the same continuation value.

The policies are deterministic. A randomised policy is an average of deterministic ones, and the schedule of requests is fixed in advance. Lean does not state these two extensions.

## Not formalized

- The [upper bound](bounds.md) and its integer certificates.
- The [bounded-degree and information extension](information.md) and the [perfect-matching theorem](perfect.md).
- Averaging over independent policy randomness or over fixed schedules satisfying the hypotheses.

## Existing Lean search

On 1 January 2027 we searched the shared `lean` package on `main` and `research`, and Mathlib at the pinned revision, for this policy theorem. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The module builds without warnings, and `scripts/verify_lean_target.py` passes on `greedy_optimal` and `play_le_value`: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
