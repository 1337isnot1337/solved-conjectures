# Lifting an indexed Berge–Fulkerson cover

The [switch-forest argument](../berge-fulkerson-parity-switch-forests.md#setup) starts with an equivalence. [Farzan Ahmed Hossain’s formalization](https://github.com/1337isnot1337/solved-conjectures/pull/2690) proved the projection from a colouring of the doubled graph to a cover. [BergeLifts.lean](BergeLifts.lean) supplies the [missing converse](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/results/berge-fulkerson/FORMALIZATION.md#not-formalized) and gives the size of each fibre of that projection.

## Statement

Fix a finite loopless cubic multigraph with edge set $`E`$, retaining distinct labels for parallel edges. A cover consists of six indexed perfect matchings, with repetitions allowed, such that each original edge belongs to exactly two matching positions. Replace each edge $`e`$ with two distinguishable copies $`(e,0)`$ and $`(e,1)`$.

* `cover_iff_six` proves that a cover exists exactly when the copies admit a colouring by six labels in which every colour class is a perfect matching.
* `count_lifts` proves that exactly $`2^{\lvert E\rvert}`$ such colourings project to any fixed indexed cover. Neither the matching positions nor the two copies are identified under relabelling.

The Lean statements use the existing endpoint-map definitions. The proof of the equivalence needs no additional degree or connectivity hypothesis. The existence question for arbitrary bridgeless cubic graphs in [issue 297](https://github.com/1337isnot1337/solved-conjectures/issues/297) remains open.

## Proof

Write $`L_e=\{t:e\in M_t\}`$. Each $`L_e`$ has two elements. Choose a bijection from the two copies of each edge to $`L_e`$. At a vertex $`v`$ and for a label $`t`$, exactly one edge of $`M_t`$ meets $`v`$. Exactly one copy of that edge gets label $`t`$, and no other incident copy can get it. Thus the colouring has perfect matching classes and projects to the original indexed cover.

Conversely, a colouring projects to this cover precisely when the set of labels on the two copies of each $`e`$ equals $`L_e`$. Surjectivity between two sets of cardinality two gives the local bijection. Distinct choices differ on some labelled copy. The choices are independent across edges, giving two possibilities per edge. For the reverse implication of `cover_iff_six` the proof applies the existing `bergeFulkerson_of_six`.

For example, take the three perfect matchings of $`K_4`$ twice each. There are six edges and hence 64 lifts of this particular indexed cover.

The underlying conjecture goes back to [Fulkerson](https://doi.org/10.1007/BF01584085) and [Seymour](https://doi.org/10.1112/plms/s3-38.3.423). The equivalence is already in the repository’s [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/results/berge-fulkerson/PROOF.md). The count records how the copy and matching labels enter that equivalence.

## Reproduction

The [replay script](verify_lifts.sh) uses Lean 4.35.0 and the repository’s pinned Mathlib. It reads [the dependency](https://github.com/1337isnot1337/solved-conjectures/blob/3936c8bb676af3bcd0d8f643068239ce7bf85915/lean/Conjectures/BergeFulkersonForest.lean) from Git at `3936c8bb676af3bcd0d8f643068239ce7bf85915`. In a shallow clone, fetch that commit first with `git fetch https://github.com/1337isnot1337/solved-conjectures.git 3936c8bb676af3bcd0d8f643068239ce7bf85915`. With the Mathlib dependencies available, run from the repository root

```sh
cd lean
lake env bash ../research/berge-fulkerson/verify_lifts.sh
```

The local run compiled both files in a temporary directory with warnings treated as errors, checked all 8 new theorem and lemma reports for `propext`, `Classical.choice` and `Quot.sound`, and replayed both modules with `leanchecker`. This is a separate research verification.
