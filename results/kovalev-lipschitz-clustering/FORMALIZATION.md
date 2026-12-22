# Lean formalization of the linear Lipschitz clustering theorem

The Lean module proves the existence and Lipschitz bound in the Theorem of [PROOF.md](PROOF.md), which answers [Kovalev, arXiv:2610.31555v1, Questions 6.5 and 6.6](https://arxiv.org/html/2610.31555v1#S6), with the stated constant $`2+32(n-1)`$. The main statement is `KovalevLipschitzClustering.linear_retraction`.

**Lean excerpt**

```lean
theorem linear_retraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ r : FiniteCluster E n → FiniteCluster E k,
      (∀ A, A.val.card ≤ k → (r A).val = A.val) ∧
      (∀ A, ((r A).val : Set E) ⊆ convexHull ℝ (A.val : Set E)) ∧
      ∀ A B, Metric.hausdorffDist ((r A).val : Set E) ((r B).val : Set E) ≤
        (2 + 32 * ((n : ℝ) - 1)) * Metric.hausdorffDist (A.val : Set E) (B.val : Set E)
```

In words: let $`E`$ be any real normed space, with no completeness or dimension assumption, and let $`1\le k\lt n`$. There is a map from the nonempty subsets of $`E`$ with at most $`n`$ points to those with at most $`k`$ points. It fixes every set with at most $`k`$ points, sends each set into its convex hull, and is Lipschitz with constant $`2+32(n-1)`$ for the Hausdorff distance.

`FiniteCluster E n` is the type of nonempty `Finset`s of `E` with at most `n` elements. The Hausdorff distance and the convex hull are Mathlib's `Metric.hausdorffDist` and `convexHull`.

Two further statements are proved:

- `linear_retraction_sharper` gives the same conclusions with the constant $`1+28(n-1)`$, for every $`k\ge1`$ and every $`n`$.
- `linear_retraction_complex` is the main theorem for complex normed spaces, by restricting scalars to $`\mathbb R`$.

## How the proof differs from the written one

The construction follows PROOF.md: the single-linkage tree, the same child weights, and an average over cut heights from $`s`$ to $`2s`$. The estimates are organised differently.

- **Tree.** The tree is a fold over the list of labelled pairs sorted by distance. Each step merges at most two components and updates their total merge height, representative and averaged representative. Averaging over cut heights becomes a finite sum in which the jump of the representative at merge height $`h`$ has weight `1 - fade s h`, the fraction of the cut heights in $`[s,2s]`$ that are at least $`h`$, so no integral is used.
- **Ties and collapses.** Two steps of equal height commute (`Inv.step_comm`), so the result depends only on the set of edges (`run_eq_run`). Steps of height zero leave positions unchanged, so coinciding labels can be identified (`run_pull`). These lemmas replace the contraction and continuity arguments.
- **Sensitivity.** For a fixed edge order, `run_start_close` compares two configurations by exact finite differences instead of derivatives. With $`m`$ labels the constant is $`1+14(m-1)`$.
- **Crossing between orders.** Along the linear interpolation, the times at which a given edge order is valid form a closed set. There are finitely many orders, and `norm_sub_le_of_cover` combines their Lipschitz bounds (`rep_sub_le`).
- **Hausdorff distance.** Two sets at distance $`\varepsilon`$ are the two projections of a relation with at most $`2n-1`$ pairs of length at most $`\varepsilon`$ (`exists_relation`). The labelled estimate is applied once to this relation, instead of twice through a common image. This gives $`1+14(2n-2)=1+28(n-1)`$.

## Scope

The upper bound, retraction property and convex-hull containment are covered for all $`1\le k\lt n`$ and all real or complex normed spaces. The following are not formalized:

- The last sentence of the Theorem, that the order $`n`$ is sharp in the supremum over $`k`$ for every nonzero normed space. It uses a cited lower bound from the literature.
- The extension to metric spaces with a Lipschitz barycenter, at the end of PROOF.md.
- The separate construction in [CONSECUTIVE.md](CONSECUTIVE.md). Its existence statement, with constant $`1+48(n-1)`$, follows from the case $`k=n-1`$ of `linear_retraction_sharper`.

Version 2 of Kovalev's paper, [arXiv:2610.31555v2](https://arxiv.org/abs/2610.31555v2) of 28 November 2026, states the constant $`6n-8`$ for all $`1\le k\lt n`$. It appeared after this repository's proof of 24 November 2026. The Lean module does not prove that sharper constant.

The proof has no `sorry` and no added axioms. All three theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/KovalevLipschitzClustering.lean)
