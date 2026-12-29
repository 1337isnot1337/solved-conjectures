# Lean formalization

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3805) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

An [earlier Lean draft by Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/2ce34ba9093dbce3a0408fafdf20e324c4c99c51/lean/Conjectures/KleeTilings.lean) proves the Hilbert space obstruction under geometric hypotheses and derives the covering result from a regularity assumption. The present development proves the regularity theorem and does not import that draft.

Lean 4 and Mathlib verify Theorem 1, Corollaries 2–5 and Lemmas 6–7 of [PROOF.md](PROOF.md). The proof also covers Remark 2 and the parts of Remark 1 described below. No published theorem is assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The main module is [DisjointConvexTilings.lean](../../lean/Conjectures/DisjointConvexTilings.lean). All names below are in the namespace `DisjointConvexTilings`.

## The theorem for Hilbert spaces

**Lean excerpt**

```lean
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem hilbert_no_disjointTiling (T : Set (Set E)) : ¬ IsDisjointTiling T
```

No real Hilbert space, separable or not, is the union of two or more pairwise disjoint closed convex sets with nonempty interior. The theorem `l2_no_disjointTiling` states this for the space of square summable families over any index set, and `l2_continuum_no_disjointTiling` states it for the index set of real numbers, which answers Problem 6.2 of De Bernardi, Russo and Somaglia. The tiles may be unbounded.

The theorem `hilbert_no_simple_covering` answers the second part of Klee's Question 3.4 for Hilbert spaces: they have no covering by pairwise disjoint closed convex proper subsets with nonempty interior. By `l2_card_le_of_dense` every dense subset of the space over the index set $`\Gamma`$ has at least $`\lvert\Gamma\rvert`$ elements, so the density condition in that question holds for the index set of real numbers.

## Definitions

They are in [Basic.lean](../../lean/Conjectures/DisjointConvexTilings/Basic.lean).

| Lean name | Meaning |
| --- | --- |
| `IsConvexBody C` | `C` is closed and convex and has nonempty interior |
| `IsTiling T` | `T` contains at least two sets, all are convex bodies, they cover the space, and their interiors are pairwise disjoint |
| `IsDisjointTiling T` | a tiling whose tiles are pairwise disjoint |
| `boundarySet T` | the union $`S`$ of the boundaries of the tiles |
| `IsRegularPoint T x` | `x` is in the boundary set, and some neighbourhood of `x` meets only finitely many tiles |
| `IsRotund C` | `C` is a convex body whose boundary contains no segment of positive length |
| `IsWeaklyCompact K` | the image of `K` in Mathlib's `WeakSpace` is compact |
| `IsWCG X` | the closed linear span of some weakly compact set is the whole space |
| `IsFlatPoint T x` | some open neighbourhood of `x` meets exactly two tiles, and in it the boundary set agrees with a closed hyperplane (defined in [Corollaries.lean](../../lean/Conjectures/DisjointConvexTilings/Corollaries.lean)) |

## Statement by statement

`X` is a real Banach space in all rows.

| Written statement | Lean theorem | Content |
| --- | --- | --- |
| Theorem 1 | `regularPoints_dense` | In a weakly compactly generated space the regular points of every tiling are dense in the boundary set. |
| Corollary 2 | `flatPoints_dense` | There is a dense and relatively open subset of the boundary set that consists of flat points. |
| Corollary 3 | `no_disjointTiling`, `exists_common_point` | A weakly compactly generated space has no disjoint tiling. The second form says the same without the definitions of this module. |
| Corollary 4 | `no_rotundTiling` | A weakly compactly generated space of dimension at least 2 has no tiling by rotund bodies. |
| Corollary 5 | `chebyshev_isolated` | A Chebyshev set in a Hilbert space all of whose points are isolated consists of one point. |
| Lemma 6 | `exists_smooth_point`, `exists_smoothPair` | Smooth boundary points exist in every open set that meets the boundary, for any weakly compact set of directions, and for a sequence of such sets at once. |
| Lemma 7 | `exists_representative` | The representation lemma. The symmetry of the weakly compact convex set is not needed. |
| Remark 1 | `ell1_disjointTiling_balls`, `ell1_disjointTiling_rotund`, `ell1_conclusions_fail` | See below. |
| Remark 2 | `no_disjoint_seminorm_balls` | A weakly compactly generated space is not the union of two or more pairwise disjoint closed balls of positive radius of an equivalent norm. The Lean statement holds for every continuous seminorm. |

The introduction of the written proof names three classes of examples. They are proved in `isWCG_of_reflexive`, `isWCG_of_separable` and `isWCG_c0`. Hilbert spaces are covered by `isWCG_hilbert`.

**Remark 1.** Let $`\Gamma`$ be an infinite set with $`|\Gamma|^{\aleph_0}=|\Gamma|`$. Lean proves that $`\ell_1(\Gamma)`$ has a disjoint tiling by closed balls of radius 1, which is Klee's theorem, and a disjoint tiling by bounded rotund bodies. For the second tiling the conclusions of Theorem 1 and of Corollaries 2, 3 and 4 all fail. The theorem `mk_real_power` shows that the set of real numbers satisfies the condition on $`\Gamma`$.

## Differences from the written proof

- **No factorization theorem and no Asplund spaces.** The written proof of Lemma 6 cites the theorem of Davis, Figiel, Johnson and Pełczyński and the differentiability of convex functions on reflexive spaces. The Lean proof uses neither. It shows directly, in `Sublin.dense_smooth`, that a continuous gauge is differentiable uniformly in the directions of a weakly compact set at the points of a dense set. The argument passes to a separable subset. There the weakly compact set of directions is metrizable, so the functionals restricted to it lie in a separable space of continuous functions, and Baire's theorem gives the claim.
- **Sets of directions.** In place of the sets $`nK`$ the proof of Theorem 1 uses iterated sumsets of the balanced hull of a generating weakly compact set (`dirs`). They are weakly compact but need not be convex, so the theorem of Krein and Šmulian is not needed.
- **Lemma 7 in the proof of Theorem 1.** Since these sets need not be convex, Theorem 1 uses the variant `exists_mem_codeSpan`. It approximates values on finitely many functionals and takes a weak cluster point. Lemma 7 itself is proved separately.
- **Steering directions.** The countable set of directions is coded by finite lists of rational multiples of chosen vectors, and each code is used infinitely often.

## What is not covered

- Remark 1 also cites the theorem of De Bernardi and Veselý that $`\ell_1(\Gamma)`$ has a disjoint tiling by bounded *locally uniformly rotund* bodies. The Lean tiling consists of bounded rotund bodies. This is enough for the failure of Corollary 4.
- Remarks 3 and 4 are comments on the proof and have no Lean counterpart.
- The history and the results of other authors in README.md and SOURCES.md are not formalized, apart from Corollary 5 and the tiling by balls in Remark 1.

## Source files

- [Basic.lean](../../lean/Conjectures/DisjointConvexTilings/Basic.lean): definitions and weakly compact sets
- [Smooth.lean](../../lean/Conjectures/DisjointConvexTilings/Smooth.lean): Lemma 6
- [Directions.lean](../../lean/Conjectures/DisjointConvexTilings/Directions.lean): sets of directions and Lemma 7
- [Main.lean](../../lean/Conjectures/DisjointConvexTilings/Main.lean) and [TheoremOne.lean](../../lean/Conjectures/DisjointConvexTilings/TheoremOne.lean): Theorem 1
- [Corollaries.lean](../../lean/Conjectures/DisjointConvexTilings/Corollaries.lean): Corollaries 2 to 4 and Remark 2
- [Examples.lean](../../lean/Conjectures/DisjointConvexTilings/Examples.lean): examples, Hilbert spaces and Corollary 5
- [EllOne.lean](../../lean/Conjectures/DisjointConvexTilings/EllOne.lean) and [EllOneRotund.lean](../../lean/Conjectures/DisjointConvexTilings/EllOneRotund.lean): Remark 1

To check everything, run `lake build Conjectures.DisjointConvexTilings` in the `lean` directory.
