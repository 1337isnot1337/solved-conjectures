# Fan gain with five colors per list

The module [`lean/Conjectures/FanGainFiveLists.lean`](../../lean/Conjectures/FanGainFiveLists.lean) uses the namespace `FanGainFiveLists`.

## What is proved

`five_lists_or_four_shared_edges` proves the gain statement of the [five-list theorem](five.md). Let the base graph be triangle-free and finite, with a finite list of colors at each vertex, and fix a maximum packing. Suppose every vertex either has at most five colors or has at most four colored edges whose end lists share two colors. Then

- some maximum packing colors the same edges, and
- some set `T` of vertices with positive degree in `D` satisfies `|D| + |E(B[T])| ≤ ∑ x ∈ T, d x`.

The degree condition counts only colored edges, so it is implied by the condition `d_{H₂}(x) ≤ 4` of the written theorem. The definitions of packings, fans, `D`, `d` and the conflict graph follow the [six-list mission statement](../../integrations/prove2me/Definitions/Def_Prove2MeJandhyalaFanGain.lean), with an arbitrary finite ordered vertex type and finite color type.

## Supporting theorems

| Declaration | Statement |
|---|---|
| `fan_eq` | changing colors only at one center while keeping the same colored edges leaves its fan unchanged |
| `local_estimate` | the estimate for assignments of distinct representatives at one center |
| `exists_gain` | the bound from a random order of the vertices |

## What is not proved

- The [six-list theorem](six.md), including the mission goal that states it.
- The triangle cover of size at most twice the packing number that the gain yields.
- The bounded-list obstructions, the ratio estimate and the addenda.

## Differences from the written proof

The random order of the vertices of positive degree is replaced by the exact average over all orderings of the whole vertex set. The inclusion `R_x ∩ R_y = ∅` across uncolored edges, which the written proof uses to build the cover, is not needed for the gain.

## Existing Lean search

On 31 December 2026 we searched every branch of this repository and its pull requests. We found the mission statements, and an [external Lean proof](../../integrations/mission-proofs/bounded_counterexample.lean) of the obstruction with at most 46 colors. We found no Lean for the positive results.

## Checks

The targeted Lean check compiled the module, checked the declarations for unapproved axioms and replayed the proof in the kernel.

## Credit

The mathematics is by OpenAI Codex and Cinna Davis, following Vamshi Jandhyala's question and fan method. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [five-list formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3968) with Claude Sonnet 5.6.
