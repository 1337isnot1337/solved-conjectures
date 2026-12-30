# Lean formalization: minimal actions with uniformly positive mean dimension

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3914) with Claude Opus 5.6. Claude found the construction and wrote the proof for Cinna Davis’s project.

F. García-Ramos and H. Li ask in [Question 4.48 of their survey](https://arxiv.org/abs/2401.10012) whether an amenable group has a non-trivial minimal action with uniformly positive mean dimension. The Lean development proves the positive answer for every countably infinite amenable group. It covers Theorem 1, Corollary 2, Lemma 3, Proposition 4, Lemma 5 and Lemma 6 of the written proof and has no unproved hypotheses. All declarations are in the namespace `MinimalUpmd`.

## Main statements

**Lean excerpt**

```lean
theorem exists_minimal_uniformlyPositiveMeanDimension (Γ : Type u) [Group Γ] [Countable Γ] [Infinite Γ]
    (hΓ : IsAmenable Γ) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : MulAction Γ X), CompactSpace X ∧
      TopologicalSpace.MetrizableSpace X ∧ ContinuousConstSMul Γ X ∧ Nontrivial X ∧
      MulAction.IsMinimal Γ X ∧ UniformlyPositiveMeanDimension Γ X
```

This is Corollary 2. The space has more than one point, and Mathlib's `MulAction.IsMinimal` says that every orbit is dense.

**Lean excerpt**

```lean
theorem exists_minimal_independent (Γ : Type*) [Group Γ] [Countable Γ] [Infinite Γ] :
    ∃ X : Set (Γ → I), IsClosed X ∧ (∀ g : Γ, ∀ x ∈ X, shift g x ∈ X) ∧ X.Nontrivial ∧
      (∀ x ∈ X, X ⊆ closure (range fun g : Γ => shift g x)) ∧
      ∀ x₀ ∈ X, ∀ x₁ ∈ X, x₀ ≠ x₁ → ∀ O₀ O₁ : Set (Γ → I), IsOpen O₀ → IsOpen O₁ →
        x₀ ∈ O₀ → x₁ ∈ O₁ → ∃ q : ℝ, 0 < q ∧ ∀ F : Finset Γ, ∃ J ⊆ F, q * F.card ≤ J.card ∧
          ∃ Φ : (J → I) → Γ → I, Continuous Φ ∧ ∀ t, Φ t ∈ X ∧ ∀ h : J,
            (t h = 0 → shift (h : Γ)⁻¹ (Φ t) ∈ O₀) ∧ (t h = 1 → shift (h : Γ)⁻¹ (Φ t) ∈ O₁)
```

This is Theorem 1, for every countably infinite group. Here `I` is the unit interval and `shift g y` is the point with the values $`y(g^{-1}h)`$. The open sets of $`X`$ are given as traces of open sets of the full space.

## Definitions

* `IsFolner F`: the sets $`F_n`$ are finite and nonempty, and for every nonempty finite $`K`$ and every $`\delta>0`$ the inequality $`\lvert KF_n\mathbin{\triangle}F_n\rvert\le\delta\lvert F_n\rvert`$ holds for all large $`n`$. `IsAmenable Γ` says that such a sequence exists. These are the definitions of the survey.
* `coverOrd` and `coverDim` are the numbers $`\mathrm{ord}(\mathcal V)`$ and $`D(\mathcal U)`$ of Definition 4.45, and `joinCover F U` is the join of the covers $`g^{-1}\mathcal U`$ for $`g\in F`$.
* `HasMeanDimension Γ U L`: for every Følner sequence the numbers $`D(\mathcal U^{F_n})/\lvert F_n\rvert`$ tend to $`L`$, as in Definition 4.46. This is meant for amenable groups. Without a Følner sequence the condition is empty, and Corollary 2 assumes that the group is amenable. For an amenable group $`L`$ is unique (`HasMeanDimension.unique`), and for a finite open cover of a compact Hausdorff space one Følner sequence determines it (`hasMeanDimension_of_tendsto`).
* `UniformlyPositiveMeanDimension Γ X`: for every cover by two open sets that are both not dense there is a number $`L>0`$ that is its mean dimension.

The written proof uses the alphabets $`[0,1]\times\{0,1\}^n`$. In Lean all levels share the alphabet $`[0,1]\times\{0,1\}^{\mathbb N}`$, and in a set of level $`n`$ the marker coordinates from $`n`$ on are blank. The properties (W), (M) and (N) are `PropW`, `PropM` and `PropN`, and `Level` collects them.

## The other numbered statements

| Written statement | Lean theorem |
| --- | --- |
| Lemma 3 (gluing) | `exists_glue` |
| Proposition 4 (adding a marker set) | `addMarkers_level` |
| Lemma 5 (random separated sets) | `prob_mem_le` |
| Lemma 6 (sparse legal sets) | `exists_sparse_legal` |

`Params` contains the conditions (2) and (3) of Proposition 4. Lemma 3 holds in Lean for an arbitrary index set. Lemma 6 only uses the parts $`D\subset D_1`$ and $`D_1D_1^{-1}\subset E`$ of (3), and its random set is built with independent coins instead of independent uniform numbers.

## Published results that are proved here

* Lebesgue's covering theorem for cubes is `exists_mem_many`. It is derived from Brouwer's fixed point theorem for bounded maps, which the module [FixedPoint](../../lean/Conjectures/TreeTreewidthGrids/FixedPoint.lean) of another result provides.
* The limit in the definition of mean dimension exists and does not depend on the Følner sequence. This is `exists_hasMeanDimension`, for every finite open cover of a compact Hausdorff space. It uses the subadditivity of $`D`$ (`coverDim_joinCover_union`) and the Ornstein–Weiss lemma for monotone functions (`exists_folner_limit`), which is proved by quasi-tilings.

## Finite groups

`not_uniformlyPositiveMeanDimension_of_finite` shows that the group has to be infinite: no minimal action of a finite group on a Hausdorff space with more than one point has uniformly positive mean dimension.

## An example of the hypothesis

`isAmenable_int` shows that the infinite cyclic group is amenable in the sense of `IsAmenable`, so Corollary 2 applies to it.

## Not covered

The remarks in Section 7 of the written proof are not formalized, in particular the upper bound $`1`$ for the mean dimension of the whole action.

## Source files

* [Main file](../../lean/Conjectures/MinimalUpmd.lean): Corollary 2 and finite groups.
* [Basic](../../lean/Conjectures/MinimalUpmd/Basic.lean): the three properties, links and Lemma 3.
* [Marker](../../lean/Conjectures/MinimalUpmd/Marker.lean) and [MarkerLink](../../lean/Conjectures/MinimalUpmd/MarkerLink.lean): Proposition 4.
* [Construct](../../lean/Conjectures/MinimalUpmd/Construct.lean): the construction of the set and its minimality.
* [Sparse](../../lean/Conjectures/MinimalUpmd/Sparse.lean): Lemmas 5 and 6.
* [Cubes](../../lean/Conjectures/MinimalUpmd/Cubes.lean): Theorem 1.
* [Covering](../../lean/Conjectures/MinimalUpmd/Covering.lean): Lebesgue's covering theorem.
* [OrnsteinWeiss](../../lean/Conjectures/MinimalUpmd/OrnsteinWeiss.lean): Følner sequences and the Ornstein–Weiss lemma.
* [CoverDimension](../../lean/Conjectures/MinimalUpmd/CoverDimension.lean): the definition and the existence of mean dimension.

All theorems named on this page depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
