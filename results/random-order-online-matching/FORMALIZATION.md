# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [this formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3986) with Claude.

**Status: partial.** [`NestedHiddenPolicy.lean`](../../lean/Conjectures/NestedHiddenPolicy.lean) checks the [optimal policy for nested hidden sets](policy.md). The [0.8169 bound](README.md) is not formalized.

## Model

Labels form a finite type `A`. A hidden assignment gives each label a natural-number type, and `T` is the set of possible assignments. It is assumed closed under relabelling, as the assignments with prescribed multiplicities are. The prior is uniform on `T`. A `Request` names a pool `j`, containing the labels of type at most `j`, and a function `μ`: each particular set of `m` labels inside the pool is shown with chance `μ m`. `Proper T rs` says these chances are nonnegative and sum to one on every assignment. Sampling with or without replacement has this form.

`play T π rs h F w` is the expected number of matches of a policy `π` that sees all earlier neighbour sets and the present one, without normalising by the total weight. An illegal choice counts as a pass. `greedy` matches a free neighbour whose cap, the smallest pool it has appeared in, is largest.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `NestedHiddenPolicy.greedy_optimal` | For every sequence of requests and every policy, the greedy rule has at least as large an expected number of matches, provided `k` bounds every type. |
| `NestedHiddenPolicy.play_le_value` | No policy exceeds the Bellman value. |
| `NestedHiddenPolicy.simulate` | Losing a label of higher type instead of one of lower type is no better, by swapping the two in what is observed. |

The policies are deterministic. A randomised policy is an average of deterministic ones, and the schedule of requests is fixed in advance. Lean does not state these two extensions.

## Not formalized

- The [upper bound](bounds.md) and its integer certificates.
- The [bounded-degree and information extension](information.md) and the [perfect-matching theorem](perfect.md).
- Randomised policies and random schedules, which follow by averaging.

## Existing Lean search

On 1 January 2027 we searched the shared `lean` package on `main` and `research`, and Mathlib at the pinned revision, for this policy theorem. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The module builds without warnings, and `scripts/verify_lean_target.py` passes on `greedy_optimal` and `play_le_value`: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
