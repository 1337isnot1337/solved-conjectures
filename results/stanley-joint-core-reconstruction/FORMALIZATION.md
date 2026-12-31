# Lean formalization

[`StanleyCoreProfile.lean`](../../lean/Conjectures/StanleyCoreProfile.lean) proves the recovery of the joint cut profile in [Section 1 of the proof](PROOF.md). The status is partial: the reconstruction criteria of the later sections are not formalized, and Stanley's conjecture remains open.

## Statement

```text
theorem joint_profile (hw : ∀ v, 2 ≤ w v) (hw' : ∀ v, 2 ≤ w' v) {d : ℕ} (hd : ∀ v, d ∣ w v)
    (hcard : Fintype.card V + 1 ≤ d)
    (h : subsetTypes (corona w Q) = subsetTypes (corona w' Q')) :
    coreProfile w Q = coreProfile w' Q'
```

## Definitions

- `corona w Q` is the graph `Q` with `w v - 1` pendant leaves at each vertex `v`. A proper tree is `corona w Q` for its core `Q`, with `w v ≥ 2`.
- `subsetTypes G` is the multiset, over all sets of edges of `G`, of the multisets of component sizes.
- `coreProfile w Q` is the multiset, over all sets of core edges, of the multisets of pairs (weight, number of vertices) of the components.

The chromatic symmetric function does not appear in the Lean statement. Stanley's expansion writes it as the sum over edge sets `S` of `(-1)^|S| p_λ(S)`. For a tree on `N` vertices the sign is `(-1)^(N - number of parts)`, so two trees have equal functions exactly when their `subsetTypes` agree. This identification is cited and not formalized.

The statement is slightly more general than the written one: the cores may be any finite graphs, the divisibility is assumed for one side only, and the two numbers of core vertices and weight multisets are derived (`weights_eq`).

## Proof route

`subsetTypes_corona` computes the component sizes of every spanning subgraph. Records with fewer omitted leaves than core vertices are read off from the sizes. `sum_neg_one_choose` gives the triangular change of basis, and a single monomial then isolates each profile. This replaces the alignment of equal weights and the factorial factors of the written argument.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, the other branches, Mathlib and upstream issues and pull requests. We found no Lean for this theorem. The chromatic polynomial definitions in `LiChromatic.lean` concern a different problem.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean formalization with Claude.
