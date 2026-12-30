# Lean formalization of the two invariant measures on a homogeneous compact space

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3893) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The Lean development proves Theorem 1 and Theorem 2 of the [written proof](PROOF.md), the answers to Problem 442Z and Problem FK, and Remark 1. It assumes no cited theorem as a hypothesis. All names below are in the namespace `HomogeneousCompactTwoInvariantMeasures`.

## Main theorems

* `theorem1`: there is a compact Hausdorff space $`X`$ that is zero-dimensional, separable, first countable and not metrizable, such that any two points of $`X`$ are exchanged by a homeomorphism. There are two different measures on $`X`$ such that the set of all Radon probability measures that are invariant under all homeomorphisms of $`X`$ is the segment between them.
* `theorem2`: on every space that is homeomorphic to Mathlib's `cantorSet` there are two different atomless Borel probability measures such that for all points $`x,y`$ some homeomorphism preserves both measures and maps $`x`$ to $`y`$.
* `problem_442Z`: it is not true that every compact Hausdorff space with a transitive group of all homeomorphisms has at most one Radon probability measure that is invariant under this group.
* `problem_FK`: there are a transitive subgroup of the group of homeomorphisms of the Cantor set and two nonzero invariant Radon measures such that neither is a multiple of the other.
* `not_invariant_of_perfect` and `not_metrizable_of_invariant` (Remark 1): on a compact zero-dimensional second countable Hausdorff space without isolated points no Borel probability measure is invariant under all homeomorphisms. An infinite homogeneous zero-dimensional compact Hausdorff space with an invariant probability measure is not metrizable.

**Lean excerpt**

```lean
theorem theorem1 : ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X)
    (_ : BorelSpace X), CompactSpace X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧ SeparableSpace X ∧
      FirstCountableTopology X ∧ ¬ MetrizableSpace X ∧
      (∀ x y : X, ∃ h : X ≃ₜ X, h x = y ∧ h y = x) ∧
      ∃ μ₁ μ₂ : Measure X, μ₁ ≠ μ₂ ∧
        {ν : Measure X | IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ h : X ≃ₜ X, ν.map h = ν} =
          segment ℝ≥0 μ₁ μ₂
```

## What the definitions model

* A Radon probability measure on a compact Hausdorff space is a Borel measure with `IsProbabilityMeasure` and `Measure.Regular`. A measure is invariant under a homeomorphism `h` if `ν.map h = ν`.
* `ZeroDimensionalSpace` is Mathlib's class of spaces with a basis of clopen sets. `X ≃ₜ X` is the type of all homeomorphisms.
* `segment ℝ≥0 μ₁ μ₂` is the set of all combinations $`p\mu_1+q\mu_2`$ with $`p,q\ge0`$ and $`p+q=1`$.
* `B` is the Cantor set of Section 2 and `Lam` is the group $`\Lambda`$. The measures `m false` and `m true` are $`\mu_+`$ and $`\mu_-`$. The type 0 of a cell is `false`. The number `K n` is $`k_{n+1}`$.
* `Spl A` is the space $`X_A`$ of Section 4. A point is a point of `B` with a side, and the side is a choice only over `A`. The topology is induced by the embedding in $`B\times\{0,1\}^A`$.

## The steps of the proof

| Written proof | Lean |
| --- | --- |
| Properties (Λ1), (Λ2), (Λ3) | `map_m`, `eq_on_cell`, `exists_mem_cell` |
| Lemma 1 | `exists_mem_Lam`, `exists_clopen_subset` |
| Lemma 2 | `exists_halves`, `v_halves_mem_Gam` |
| Lemma 3 | `Spl.isClopen_nb`, `Spl.nhds_hasBasis`, `Spl.dense_lift`, `Spl.hat` |
| Lemma 4 | `Spl.finite_cut`, `Spl.exists_lift`, `ext_of_clopen`, `Spl.lift_singleton`, `Spl.lift_injective`, `Spl.map_hat_lift`, `Spl.existsUnique_lift` |
| Lemma 5 | `Spl.exists_exchange` |
| Lemma 6 | `exists_set` |
| Proposition 7 | `Spl.map_homeo` |
| Classification of the invariant measures | `exists_combination`, `Spl.mem_segment` |

There are small differences from the written proof. Lemma 5 is proved for all atomless probability measures on `Spl A` that are invariant under the action of `Lam`. In Lemma 6 the set `Q` is any countable dense set and not only an orbit. The recursion uses the uncountable Borel sets in place of the perfect sets. The proof of Proposition 7 uses only that the fibres in statement (7) are finite. The written bound of two points is `Spl.encard_limit_fiber_le_two`.

Brouwer's characterization of the Cantor set is proved as `nonempty_homeomorph_cantor`. It is needed to compare `B` with `cantorSet` and for Remark 1.

## Not covered

The historical and bibliographical statements are not formalized. These are the comparison with Fremlin's note on metric spaces in Section 1 and Remarks 2 and 3. Neither the written proof nor the Lean development answers Problem 442Z for metrizable spaces.

## Source

The main file is [HomogeneousCompactTwoInvariantMeasures.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures.lean). The parts of the proof are in these files:

* [Clopen.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Clopen.lean): Radon measures from finitely additive functions on clopen sets
* [Cells.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Cells.lean), [Values.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Values.lean), [Group.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Group.lean): Section 2 and Lemma 1
* [Halves.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Halves.lean): Lemma 2
* [Space.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Space.lean): Lemma 3 and most of Lemma 4
* [Homogeneous.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Homogeneous.lean): Lemma 5 and the rest of Lemma 4
* [Recursion.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Recursion.lean): Lemma 6
* [Invariant.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Invariant.lean): Proposition 7 and the invariant measures on `B`
* [Cantor.lean](../../lean/Conjectures/HomogeneousCompactTwoInvariantMeasures/Cantor.lean): Brouwer's theorem and Remark 1
