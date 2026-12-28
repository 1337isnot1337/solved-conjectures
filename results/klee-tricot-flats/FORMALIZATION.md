# Lean formalization: flats in convex tilings

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3753) with Claude Opus 5.6.

Every numbered result of the [written proof](PROOF.md) is proved in Lean 4, including the case of order one, which the written proof takes from the paper of Klee and Tricot. No published theorem is assumed.

**Which statement this is.** The 1987 paper prints that each tile contains a flat of codimension at least $`s`$. That sentence is trivially true, because a point of a tile is such a flat (`printed_version_trivial`). The formalized conjecture is the "at most" version. Reading the printed inequality as a misprint is our inference, and we know of no published erratum.

Sources, all in the namespace `KleeTricotFlats`:

- [Definitions](../../lean/Conjectures/KleeTricotFlats/Basic.lean)
- [Order one](../../lean/Conjectures/KleeTricotFlats/Smooth.lean)
- [Products, balls, cubes and bounded tiles](../../lean/Conjectures/KleeTricotFlats/Products.lean)
- [Theorem 1 and its consequences](../../lean/Conjectures/KleeTricotFlats.lean)

## Definitions

The space `X` is a real topological vector space. Where completeness is needed, the hypothesis is `IsCompletelyMetrizableSpace X`, which every complete metric linear space satisfies.

- `IsBody C`: `C` is closed and convex and has nonempty interior.
- `IsTiling 𝒯`: the members of `𝒯` are bodies, they cover `X`, and different members have disjoint interiors.
- `suppCone C p`: all linear functionals (continuity is not required) whose maximum on `C` is attained at `p`. `suppDim C p` is the dimension of its linear span.
- `HasOrderAtMost 𝒯 s`: `suppDim C p ≤ s` for each tile `C` and each `p ∈ C`. At interior points the cone is zero (`suppCone_of_mem_interior`), so this is a condition on boundary points only (`hasOrderAtMost_iff_frontier`).
- `codim M`: the dimension of `X ⧸ M`. `ContainsTranslate C M`: some translate of the linear subspace `M` lies in `C`.
- `functionalDim X`: the dimension of the space of continuous linear functionals, called $`m`$ in the written proof.

All dimensions are cardinal numbers, so an infinite dimension is never read as zero.

**Lean excerpt**

```lean
def AtMostConjecture (s : ℕ) : Prop :=
  ∀ 𝒯 : Set (Set X), 𝒯.Countable → IsTiling 𝒯 → HasOrderAtMost 𝒯 s →
    ∀ C ∈ 𝒯, ∃ M : Submodule ℝ X, codim M ≤ s ∧ ContainsTranslate C M
```

## Theorem 1

`atMostConjecture_iff` decides the "at most" version for every $`s\ge1`$ and every completely metrizable `X`. It holds exactly if $`s=1`$ or `X` has at most $`s`$ linearly independent continuous linear functionals. The assumption $`\dim X\ge s`$ of the paper is not needed.

**Lean excerpt**

```lean
theorem atMostConjecture_iff [IsCompletelyMetrizableSpace X] {s : ℕ} (hs : 1 ≤ s) :
    AtMostConjecture X s ↔ s = 1 ∨ functionalDim X ≤ s
```

`exists_counterexample` gives the bound in part (b). It holds in every real topological vector space.

**Lean excerpt**

```lean
theorem exists_counterexample (X : Type u) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {s : ℕ} (hs : 1 ≤ s) :
    ∃ 𝒯 : Set (Set X), 𝒯.Countable ∧ IsTiling 𝒯 ∧ HasOrderAtMost 𝒯 s ∧
      ∃ C ∈ 𝒯, ∀ M : Submodule ℝ X, ContainsTranslate C M →
        min (functionalDim X) ((s * (s + 1) / 2 : ℕ) : Cardinal) ≤ codim M
```

For $`s\ge2`$ and $`m\gt s`$ the minimum is at least $`s+1`$ (`succ_le_min`), so the conjecture fails (`not_atMostConjecture`). `theorem_one_b` states part (b) in one theorem.

The two consequences stated after Theorem 1 are `not_atMostConjecture_euclidean` ($`\mathbb R^d`$ with $`d\gt s\ge2`$) and `not_atMostConjecture_banach` (every infinite-dimensional Banach space and every $`s\ge2`$).

## The other written statements

| Written proof | Lean theorem |
| --- | --- |
| Section 1, disc, squares and pieces of the round column | `simplest_example`, `codim_of_containsTranslate_disc_piece` |
| Section 2, formula (1) for products | `suppDim_prod`, `suppDim_univ` |
| Section 2, balls and cubes | `suppDim_closedBall`, `suppDim_closedBall_radius`, `suppDim_le_finrank` |
| Section 2, open sets are unions of dyadic cubes | `exists_cubes` |
| Proposition 2, bounded tiles | `exists_tiling_bounded_tile` |
| Section 4, preimages of tilings | `IsTiling.preimage`, `HasOrderAtMost.preimage` |
| Part (a), few functionals | `atMostConjecture_of_functionalDim_le` |
| Part (a), invariance under the common kernel, and its codimension | `IsBody.add_mem_of_mem_commonKernel`, `codim_commonKernel` |
| Part (a), order one | `atMostConjecture_one` |
| Remark 3, the lower bound for $`c(s)`$ and $`c(1)=1`$ | `triangular_mem_lineFreeDims`, `isGreatest_lineFreeDims_one` |

## Order one

The written proof shows that the tiles are plump and then cites Corollary 3.2 of the paper. The Lean proof does not use that corollary. It is a direct argument with the Baire category theorem.

1. If the supporting cones of a body have dimension at most one, then every direction that points strictly to the inner side of a supporting hyperplane enters the interior of the body (`smooth_of_suppDim_le_one`).
2. Call a point good if it has a neighbourhood in which every tile contains each of its supporting hyperplanes. The bad points form a closed set. If it is not empty, then by Baire there are a bad point and a neighbourhood of it in which all bad points lie in one tile $`A`$.
3. All other tiles then contain their supporting hyperplanes near that point, also across $`A`$ (`flatOn_of_flat_off`).
4. If $`A`$ itself did not, there would be two other tiles whose supporting hyperplanes cross close to a boundary point of $`A`$. Their interiors would meet (`flat_at_of_others`, `no_crossing`). So there are no bad points.
5. Hence every tile other than the whole space contains a closed hyperplane.

## Not covered

- The full conclusion of Corollary 3.2, that all tiles are preimages of intervals under one functional. Only the hyperplane in each tile is proved, which is what the conjecture asks for.
- Remark 2 and the known case of locally finite tilings of $`\mathbb R^d`$.
- The explicit form of the bounded tile as a product of balls, mentioned after Proposition 2.
- The open question whether $`c(2)`$ is finite.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
