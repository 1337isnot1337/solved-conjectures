# Lean formalization: the cut criterion

Module: [`lean/Conjectures/PathPerfectThreeIsolates.lean`](../../lean/Conjectures/PathPerfectThreeIsolates.lean). Namespace: `PathPerfectThreeIsolates`.

## What is proved

`spanning_path_tfae` proves the [cut criterion](TRACEABILITY-CUT.md) for graphs with a maximum independent set `I` of size at least five. Let `G` be a finite vertex-critical graph with no induced `P₃ + 3P₁`. The following are equivalent.

1. `G` has a spanning path.
2. Deleting any vertex set `S` leaves at most `|S| + 1` components.
3. At least `|I| - 1` vertices have two or more neighbors in `I`.

`exists_spanning_path` is the implication from 3 to 1.

`Critical G K` states that `G` has no proper coloring with `K` colors while every vertex deletion has one. `Free G` states that there is no induced three-vertex path together with three isolated vertices.

## Not formalized

- Independence number at most four. The written proof uses a theorem of Jedličková and Kratochvíl for this case.
- The [ten-color bound](TEN-COLORS.md), including path-perfectness.
- The [forced forest](OMISSION-FOREST.md).

## Differences from the written proof

- The case of chromatic number three is not reduced to odd cycles. A shortest odd closed walk in such a graph is shown to visit every vertex once.
- A cycle through the added universal vertex is used as in the note, with positions indexed cyclically.

## Existing Lean search

On 31 December 2026 we searched every branch of this repository. We found no Lean for this result. `ClawPathPerfect.lean` and `CoDiamondPathPerfect.lean` concern other forbidden graphs.

## Checks

The module builds under the pinned toolchain. The targeted gate reports only `propext`, `Classical.choice` and `Quot.sound` and replays the module in the kernel. No independent review.

## Credit

The mathematics is from the Cinna Davis project, as recorded in the [source and self-audit](AUDIT.md). The question is due to Cameron and Clow. The successor and clique-segment argument follows Liu and Tian. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude.
