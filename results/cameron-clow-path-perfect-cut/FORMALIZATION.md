# The cut criterion for spanning paths and the ten-color range

Four modules use the namespace `PathPerfectThreeIsolates`.

- [`PathPerfectThreeIsolates.lean`](../../lean/Conjectures/PathPerfectThreeIsolates.lean) proves the cut criterion.
- [`PathPerfectTenColors.lean`](../../lean/Conjectures/PathPerfectTenColors.lean) studies colorings of the connectors and branches with one exception.
- [`PathPerfectForest.lean`](../../lean/Conjectures/PathPerfectForest.lean) constructs the forced forest and proves a strict Hall inequality.
- [`PathPerfectTen.lean`](../../lean/Conjectures/PathPerfectTen.lean) proves the spanning path theorem through chromatic number ten.

## What is proved

`spanning_path_tfae` proves the [cut criterion](TRACEABILITY-CUT.md) for finite vertex-critical graphs with no induced `P₃ + 3P₁`. Let `I` be a maximum independent set of such a graph `G` and suppose `|I| ≥ 5`. The following are equivalent.

1. `G` has a spanning path.
2. Deleting any vertex set `S` leaves at most `|S| + 1` components.
3. At least `|I| - 1` vertices outside `I` have two or more neighbors in `I`.

`exists_spanning_path` is the implication from 3 to 1.

`Critical G K` states that `G` has no proper coloring with `K` colors while every vertex deletion has one. `Free G` states that there is no induced three-vertex path together with three isolated vertices.

Under these hypotheses, `exists_spanning_path_of_le_nine` gives a spanning path when `K ≤ 9`. Since `Critical G K` makes the chromatic number `K + 1`, this proves the vertex-critical case of the [ten-color bound](TEN-COLORS.md) for independence number at least five.

The proof assumes that condition 3 fails and builds the [forced forest](OMISSION-FOREST.md). Once no more branches can be removed, `Forest.strict_hall` applies to every nonempty set of protected roots whose groups are cliques. The unmarked connectors that miss a marked connector in one of these groups outnumber the chosen roots. `Forest.two_open` gives at least two unprotected roots. `Bad.false_of_le_nine` rules out this obstruction when `K ≤ 9`.

## What remains outside Lean

- Independence number at most four. The written proof uses a theorem of Jedličková and Kratochvíl for this case.
- Path-perfectness of every graph in the class through chromatic number ten. This needs the smaller independence numbers and the passage to an induced subgraph of full chromatic number.
- The general [capacity bound](TEN-COLORS.md#a-capacity-bound-valid-without-a-chromatic-cutoff). The ten-color proof does not need it.

## Differences from the written proof

- The proof uses the vertices outside `I` with at least two neighbors in `I` as the cut.
- Where the note uses the capacity bound, a branch with no unmarked exception takes a second moved connector, which the two-loss argument allows.
- In the case of chromatic number three, Lean shows that deleting the initial vertex from the vertex list of a shortest odd closed walk gives a spanning path.
- A cycle through the added universal vertex is used as in the note, with positions indexed cyclically.

## Existing Lean search

On 31 December 2026 the contributor reported finding no earlier Lean proof of this result on the repository branches. `ClawPathPerfect.lean` and `CoDiamondPathPerfect.lean` concern other forbidden graphs.

## Checks

The contributor reported that all four modules built under the pinned toolchain, the kernel replay passed and the targeted audit found only `propext`, `Classical.choice` and `Quot.sound`. The contributor reported no independent review at submission.

## Credit

The mathematics is from the Cinna Davis project, as recorded in the [source and self-audit](AUDIT.md). The question is due to Cameron and Clow. The successor and clique-segment argument follows Liu and Tian. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean proofs of the cut criterion and the ten-color case](https://github.com/1337isnot1337/solved-conjectures/pull/3974) with Claude Sonnet 5.6.
