# Lean formalization for Gyárfás’s nearly bipartite graph conjecture

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the partial Lean proof in [#4028](https://github.com/1337isnot1337/solved-conjectures/pull/4028) with Claude Opus 5.6. The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-nearly-bipartite/PROOF.md) treats the general case.

**This is a partial formalization. The five-vertex bound for all finite graphs is not proved in Lean.** The [written proof](PROOF.md) of that bound uses published theorems of Slilaty, Randby and Lam and topological arguments in the projective plane, which are not formalized. The Lean theorems below have no extra hypotheses and do not assume any of these results.

All names are in the namespace `GyarfasNearlyBipartite`. The [main module](../../lean/Conjectures/GyarfasNearlyBipartite.lean) imports the files linked below.

## Definitions

Graphs are Mathlib’s `SimpleGraph`. The vertex type need not be finite, since all conditions concern finite sets.

* `NearlyBipartite G` says that for every natural number $`t`$, every set of $`2t`$ vertices contains an independent set of $`t`$ vertices. The theorem `nearlyBipartite_iff` gives the equivalent condition that every finite set of vertices contains an independent set of half its size, rounded down.
* `DeletableTo G k` says that some set of at most $`k`$ vertices can be deleted so that the remaining induced graph is bipartite.
* `HasTotallyOddK4 G` says that $`G`$ contains a subdivision of the complete graph on four vertices whose six branch paths all have odd length.
* `HasOddK4 G σ` is the version with edge labels modulo two, where each of the six paths has label sum one. The theorem `hasTotallyOddK4_iff` says that the two notions agree when all labels are one.

## Theorems on graphs

**Necessary conditions.** The theorems `NearlyBipartite.not_disjoint_odd_cycles` and `NearlyBipartite.not_hasTotallyOddK4` show that a nearly bipartite graph has no two vertex-disjoint odd cycles and no totally odd subdivision. They are in [Basic.lean](../../lean/Conjectures/GyarfasNearlyBipartite/Basic.lean).

**Sharpness.** The theorem `five_is_sharp` is in [Sharp.lean](../../lean/Conjectures/GyarfasNearlyBipartite/Sharp.lean).

**Lean excerpt**

```lean
theorem five_is_sharp : NearlyBipartite sharpGraph ∧ DeletableTo sharpGraph 5 ∧
    ¬DeletableTo sharpGraph 4
```

Here `sharpGraph` is the five-by-five grid with all 40 edges subdivided once and five more edges across the reversing seam. It has 65 vertices and 85 edges. The written proof deduces near bipartiteness from Gyárfás’s characterization. The Lean proof instead counts independent sets directly and uses a kernel check over the 16,796 noncrossing partitions of ten points.

**Short odd cycles.** By `NearlyBipartite.deletableTo_of_odd_walk` a nearly bipartite graph with an odd cycle of length at most five becomes bipartite after at most five deletions. So every odd cycle of a counterexample has length at least seven, which is `NearlyBipartite.seven_le_of_not_deletableTo`. These two facts are an addition to the written proof.

**The subdivision convention.** The theorems `horizontalGraphA_not_nearlyBipartite` and `horizontalGraphB_not_nearlyBipartite` show that subdividing just the horizontal edges does not work in either coordinate convention. The sets of 40 and 26 vertices from the written proof have independence numbers exactly 19 and 12. See [Convention.lean](../../lean/Conjectures/GyarfasNearlyBipartite/Convention.lean).

**Möbius grids.** The theorem `mobiusGrid_subdivision` in [MobiusGrid.lean](../../lean/Conjectures/GyarfasNearlyBipartite/MobiusGrid.lean) proves the [grid theorem](grids.md) for all heights and widths at least three and all positive path lengths.

**Lean excerpt**

```lean
theorem mobiusGrid_subdivision {V : Type*} {G : SimpleGraph V} (hh : 3 ≤ h) (hw : 3 ≤ w)
    (S : Subdivision (mobiusGrid h w) G) (hG : NearlyBipartite G) : DeletableTo G 5
```

The path certificate with 68 subdivisions and a search tree over all switchings of the six-by-six grid are checked by the kernel.

**Small boundaries.** Two lemmas of the [projective reduction](core.md) are in [Transversal.lean](../../lean/Conjectures/GyarfasNearlyBipartite/Transversal.lean). By `BalancedOff.cliqueSum`, a transversal of one summand of a clique sum is a transversal of the whole graph when the other summand is balanced. By `BalancedOff.replace`, replacing a balanced side with at most three boundary vertices by a part that still joins them does not lower the minimum size of a transversal.

## Finite calculations

The ports are numbered from 0 to 10. All calculations run in the kernel with `decide +kernel`, through checkers that are proved correct.

**Words of length eleven.** The theorem `eleven_dichotomy` in [Eleven.lean](../../lean/Conjectures/GyarfasNearlyBipartite/Eleven.lean) treats any bits at the ports. Either exactly one exterior edge has label one, or after a rotation or reflection one of the two patterns in the [boundary calculation](eleven.md) contains a subdivision with six paths of label one. In the pattern with a tripod this holds for either bit at the center. The theorem `eleven_linked` proves the interval inequalities for the five pairs of the first pattern and for the three pairs of the second with either diagonal. The written count of 44 surviving words is not stated separately in Lean.

**Tests at specified gates.** The theorem `gateTest_hasOddK4` in [Gates.lean](../../lean/Conjectures/GyarfasNearlyBipartite/Gates.lean) checks the path lists of the six tests in the [split calculation](splits.md). The theorem `gatePairs_linked` in [GateLinks.lean](../../lean/Conjectures/GyarfasNearlyBipartite/GateLinks.lean) proves the interval inequalities for every set of pairwise admissible splits at the four branch ports of each test. By the count in the [split calculation](splits.md) these are 19,840 sets in all. The count itself is not a Lean theorem.

**Enumeration of splits.** `SplitConfiguration` lists the conditions of the split calculation, with a split at the site (0, 3) or (0, 5) and bit zero at gate 10 of port 0. The theorem `SplitConfiguration.mem_splitSolutions` in [Splits.lean](../../lean/Conjectures/GyarfasNearlyBipartite/Splits.lean) proves that at most seven configurations satisfy them, and `splitConfiguration_of_mem` shows that all seven do. The theorem `splitSolutions_words` gives their sites and words as in the written table.

**Witnesses.** The theorem `SplitConfiguration.outcome` in [SplitWitnesses.lean](../../lean/Conjectures/GyarfasNearlyBipartite/SplitWitnesses.lean) says that a configuration is the first row or satisfies `RowExcluded`. This means that there are disk pairs, possibly with a tripod, that satisfy the interval inequalities and give a subdivision with six paths of label one. For a tripod the inequalities are checked with either diagonal and the paths for either bit at the center. In the first row the exterior edges of label one have crossing numbers 0 and 2, by `firstRow_labels`.

`Linked` is only the family of interval inequalities. That they give disjoint paths in a disk network is Lam’s theorem, which is not formalized.

## What is not covered

* The bound of five for all nearly bipartite graphs.
* The proposition of the [projective reduction](core.md), which uses Slilaty’s theorem, and its steps on suppression of degree-two vertices and small separations. Only the two lemmas named above are proved.
* The [finite reduction](finite.md) to at most 330 vertices, which uses face-width and Randby’s theorem.
* The topological part of the [eleven-edge argument](eleven.md): the pseudoline description, the routing criterion, the construction of a tripod from two diagonals, and the case of six odd edges.
* The topological part of the [split calculation](splits.md). In particular the conditions in `SplitConfiguration` are not derived from an embedded graph, and the normalization by rotation, reflection and complement is not proved.
* The exchange of a split with a crossing and the conclusion of the [written proof](PROOF.md).
