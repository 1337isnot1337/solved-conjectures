# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3895) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The [Lean module](../../lean/Conjectures/HausdorffMeasuresPlaneLine.lean) proves all three parts of the theorem on Fremlin's question (*Measure Theory* 471Z(a), Problem GU) and Remark 2 of the written proof. Parts 1 and 2 take their respective cardinal hypotheses as assumptions. Part 3 needs neither. All names below are in the namespace `HausdorffMeasuresPlaneLine`.

## Definitions

- `Plane` is `EuclideanSpace ℝ (Fin 2)`. The measures are Mathlib's Hausdorff measures `μH[1]` on the plane and `μH[1 / 2]` on the line. They use coverings with the sums of $`\mathrm{diam}^d`$ without a further constant, and their values on arbitrary sets are the outer measures.
- `Cara d A` says that $`A`$ is measurable in the sense of Carathéodory for the $`d`$-dimensional outer measure.
- `IsIsomorphism g`, for a bijection $`g`$ from the plane to the line, says that $`g(A)`$ is measurable if and only if $`A`$ is measurable, and that $`g`$ preserves the measure of every measurable set.
- `nonN` is the least cardinal of a subset of $`[0,1]`$ that is not Lebesgue null. `covN` is the least number of null subsets of $`[0,1]`$ with union $`[0,1]`$.
- `IsIsomorphismOntoRange g`, for a map $`g`$ from the plane to the line, says that $`g`$ is an isomorphism onto its range with the subspace measure. The measurable subsets of the range are the traces of the measurable subsets of the line.

## Main theorems

**Lean excerpt**

```lean
theorem exists_isomorphism_of_continuum_hypothesis (hCH : continuum.{0} = ℵ₁) :
    ∃ g : Plane ≃ ℝ, IsIsomorphism g

theorem not_exists_isomorphism_of_nonN_lt_covN (h : nonN < covN) :
    ¬ ∃ g : Plane ≃ ℝ, IsIsomorphism g

theorem IsIsomorphism.not_measurable {g : Plane ≃ ℝ} (hg : IsIsomorphism g) : ¬ Measurable g

theorem IsIsomorphism.not_measurable_symm {g : Plane ≃ ℝ} (hg : IsIsomorphism g) :
    ¬ Measurable g.symm

theorem not_exists_isomorphism_onto_range_of_nonN_lt_covN (h : nonN < covN) :
    ¬ ∃ g : Plane → ℝ, IsIsomorphismOntoRange g

theorem IsIsomorphismOntoRange.not_measurable {g : Plane → ℝ} (hg : IsIsomorphismOntoRange g) :
    ¬ Measurable g
```

1. Under the continuum hypothesis the two measure spaces are isomorphic.
2. If `nonN` is less than `covN`, they are not isomorphic.
3. No isomorphism is a Borel map, and neither is the inverse of an isomorphism.
4. The last two theorems are Remark 2. Under the hypothesis of part 2 the plane is not isomorphic to any subset of the line with the subspace measure, and without this hypothesis no such isomorphism is a Borel map.

`covN_le_nonN_of_continuum_hypothesis` shows that the hypotheses of parts 1 and 2 exclude each other. `aleph0_lt_nonN` and `aleph0_lt_covN` show that both cardinals are uncountable. By `isIsomorphism_iff_outer`, an isomorphism is the same as a bijection that preserves the outer measure of every set.

## Steps of the proof

| Written proof | Lean |
| --- | --- |
| Lemma 1 | `Sys.be_le_diam` |
| Lemma 2 | `le_hausdorff_of_density` |
| Lemma 3 | `exists_borel_on_lines` |
| Lemma 4 | `Core.ae_crv`, `Core.law_height` |
| Lemma 5 | `Core.traj_bounds`, `Core.law_run_le`, `Core.prob_state` |
| Lemma 6 | `Sys.ae_mem_cell`, `Sys.ae_mem_piece`, `Sys.ae_upperDensity` |
| Lemma 7 | `exists_agrees`, `agrees_self` |
| Lemma 8 | `Sys.image_hausdorff_le` |
| Proposition 9, Corollary 10 | `exists_small_heavy`, `exists_part` |
| Proposition 11 | `eventually_good` |
| Three discs | `no_three_discs`, `not_agrees` |

The auxiliary statements are adapted to the formal proof and are not literal copies.

- The isodiametric inequality in the plane (`isodiametric`) and the isomorphism theorem for infinite σ-finite measures without atoms on standard Borel spaces are proved in the module.
- Part 1 does not use the theorem of Besicovitch and Davies. Translates of a line and of a Cantor set give the σ-finite sets of infinite measure that the method of Elekes needs.
- Lemma 3 uses averages of $`\arctan g`$, the strong law of large numbers and Lebesgue's differentiation theorem instead of medians.
- Lemma 5 is stated as bounds for the probabilities of the states after finitely many steps and for the distribution of the limit point.

## Not covered

- The written proof uses relative consistency results for the continuum hypothesis and for `nonN < covN` to deduce that ZFC cannot decide the question if ZFC is consistent. Neither those model constructions nor the independence conclusion is formalized.
- Remarks 1 and 3 of the written proof, which report results of other authors, are not formalized.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
