# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3965) with Claude Sonnet 5.6.

[`StanleyCoreProfile.lean`](../../lean/Conjectures/StanleyCoreProfile.lean) proves the recovery of the joint cut profile in [Section 1 of the proof](PROOF.md). The status is partial. The later reconstruction criteria remain outside Lean, and Stanley’s conjecture remains open.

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

The chromatic symmetric function does not appear in the Lean statement. Stanley's expansion writes it as the sum over edge sets `S` of `(-1)^|S| p_λ(S)`. For a tree on `N` vertices the sign is `(-1)^(N - number of parts)`, so two trees have equal functions exactly when their `subsetTypes` agree. Theorem 2.5 in Stanley’s 1995 paper, linked in the proof, gives this expansion. Since the power sums form a basis and the sign is fixed by the partition, each coefficient recovers the multiplicity of that partition up to the known sign. Lean starts with equality of `subsetTypes`.

The cores can be arbitrary finite simple graphs. The weights on both sides are at least two. The common divisor need only be given for one side, because `weights_eq` recovers both the number of core vertices and the multiset of their weights. The conclusion counts each joint profile with its multiplicity. It gives no correspondence between labelled edge subsets.

## Proof route

`subsetTypes_corona` computes the component sizes of every spanning subgraph. Records with fewer omitted leaves than core vertices are read off from the sizes. `sum_neg_one_choose` gives the triangular change of basis, and a single monomial then isolates each profile. This replaces the alignment of equal weights and the factorial factors of the written argument.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, the other branches, Mathlib and upstream issues and pull requests. We found no Lean for this theorem. The chromatic polynomial definitions in `LiChromatic.lean` concern a different problem.

## Checks

The module compiled with warnings treated as errors. The target audit checked every owned declaration and replayed the proof in the Lean kernel. Only `propext`, `Classical.choice` and `Quot.sound` occurred. A separate Lean check restated all three registered signatures, transferred divisibility to the second graph and specialized the theorem to three core vertices with divisor four.
