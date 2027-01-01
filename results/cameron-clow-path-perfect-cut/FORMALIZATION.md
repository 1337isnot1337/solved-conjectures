# Lean formalization: the cut criterion and the ten-color range

Namespace: `PathPerfectThreeIsolates`. Modules:

- [`PathPerfectThreeIsolates.lean`](../../lean/Conjectures/PathPerfectThreeIsolates.lean): the cut criterion.
- [`PathPerfectTenColors.lean`](../../lean/Conjectures/PathPerfectTenColors.lean): colorings of the connectors and the branches with one exception.
- [`PathPerfectForest.lean`](../../lean/Conjectures/PathPerfectForest.lean): the forced forest and the strict Hall inequality.
- [`PathPerfectTen.lean`](../../lean/Conjectures/PathPerfectTen.lean): the case of at most nine colors.

## What is proved

`spanning_path_tfae` proves the [cut criterion](TRACEABILITY-CUT.md) for graphs with a maximum independent set `I` of size at least five. Let `G` be a finite vertex-critical graph with no induced `P₃ + 3P₁`. The following are equivalent.

1. `G` has a spanning path.
2. Deleting any vertex set `S` leaves at most `|S| + 1` components.
3. At least `|I| - 1` vertices have two or more neighbors in `I`.

`exists_spanning_path` is the implication from 3 to 1.

`exists_spanning_path_of_le_nine` proves that `G` has a spanning path when it cannot be colored with `K ≤ 9` colors, every vertex deletion can, and `I` has at least five vertices. Thus the [ten-color bound](TEN-COLORS.md) holds for vertex-critical graphs of chromatic number at most ten with independence number at least five.

`Forest.strict_hall` and `Forest.two_open` are the strict Hall inequality and the two unprotected roots of the [forced forest](OMISSION-FOREST.md).

`Critical G K` states that `G` has no proper coloring with `K` colors while every vertex deletion has one. `Free G` states that there is no induced three-vertex path together with three isolated vertices.

## Not formalized

- Independence number at most four. The written proof uses a theorem of Jedličková and Kratochvíl for this case.
- Path-perfectness of every graph in the class through chromatic number ten. This needs the smaller independence numbers and the passage to an induced subgraph of full chromatic number.
- The general [capacity bound](TEN-COLORS.md#a-capacity-bound-valid-without-a-chromatic-cutoff). The ten-color proof does not need it.

## Differences from the written proof

- No minimal cut is chosen. The vertices with two or more neighbors in `I` serve as the cut.
- Where the note uses the capacity bound, a branch with no unmarked exception takes a second moved connector, which the two-loss argument allows.
- The case of chromatic number three is not reduced to odd cycles. A shortest odd closed walk in such a graph is shown to visit every vertex once.
- A cycle through the added universal vertex is used as in the note, with positions indexed cyclically.

## Existing Lean search

On 31 December 2026 we searched every branch of this repository. We found no Lean for this result. `ClawPathPerfect.lean` and `CoDiamondPathPerfect.lean` concern other forbidden graphs.

## Checks

The modules build under the pinned toolchain. The targeted gate reports only `propext`, `Classical.choice` and `Quot.sound` and replays them in the kernel. No independent review.

## Credit

The mathematics is from the Cinna Davis project, as recorded in the [source and self-audit](AUDIT.md). The question is due to Cameron and Clow. The successor and clique-segment argument follows Liu and Tian. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude.
