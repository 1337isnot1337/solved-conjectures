# Lean formalization of the periodic decomposition for semigroups

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3750) with Claude Opus 5.6.

Lean proves Theorem 1, Lemmas 2 and 3, and the three remarks in the [written proof](PROOF.md). The averaging argument differs from the written one. No published theorem is assumed.

- [Main file](../../lean/Conjectures/PeriodicDecompositionSemigroups.lean) with the collected statement `theorem_1`
- [Generalized means and the algebra of the decomposition](../../lean/Conjectures/PeriodicDecompositionSemigroups/Mean.lean)
- [Lemma 2](../../lean/Conjectures/PeriodicDecompositionSemigroups/Scalar.lean)
- [Lemma 3](../../lean/Conjectures/PeriodicDecompositionSemigroups/Classes.lean)
- [Theorem 1 and Remark 1](../../lean/Conjectures/PeriodicDecompositionSemigroups/Main.lean)
- [Remarks 2 and 3](../../lean/Conjectures/PeriodicDecompositionSemigroups/Examples.lean)

All names are in the namespace `PeriodicDecompositionSemigroups`.

## Definitions

The scalar field `𝕜` is the field of real or of complex numbers (`RCLike 𝕜`), and `E` is an arbitrary Banach space over it. The pinned Mathlib has no definition of a strongly continuous semigroup, so the development has its own.

- `IsBoundedC0Semigroup T`, for a family `T` of bounded linear operators indexed by `ℝ≥0`: `T 0` is the identity, `T (s + t) = T s * T t`, the operator norms are bounded, and every orbit map is norm-continuous on the whole half-line.
- `IsBoundedC0Group T`: the same with parameters in `ℝ`.
- `IsBoundedSemigroup T`: the same as the first without the continuity.

The left side of the equality is the kernel of the composition of the operators in the written order, `(List.ofFn fun j => T (t j) - 1).prod`. The right side is the supremum of the kernels as subspaces, which is their algebraic sum. No closure is taken.

## Theorem 1

For a bounded strongly continuous semigroup and all parameters $`t_1,\dots,t_n\ge0`$ the two sides are equal. The same holds for a bounded strongly continuous group and all real parameters. If all parameters are nonzero, the forward orbit of every vector in the left side is relatively compact.

**Lean excerpt**

```lean
theorem theorem_1 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] :
    (∀ T : ℝ≥0 → E →L[𝕜] E, IsBoundedC0Semigroup T → ∀ (n : ℕ) (t : Fin n → ℝ≥0),
      ((List.ofFn fun j => T (t j) - 1).prod).ker = ⨆ j, (T (t j) - 1).ker ∧
      ((∀ j, t j ≠ 0) → ∀ x ∈ ((List.ofFn fun j => T (t j) - 1).prod).ker,
        IsCompact (closure (range fun s => T s x)))) ∧
    (∀ T : ℝ → E →L[𝕜] E, IsBoundedC0Group T → ∀ (n : ℕ) (t : Fin n → ℝ),
      ((List.ofFn fun j => T (t j) - 1).prod).ker = ⨆ j, (T (t j) - 1).ker ∧
      ((∀ j, t j ≠ 0) → ∀ x ∈ ((List.ofFn fun j => T (t j) - 1).prod).ker,
        IsCompact (closure ((fun s => T s x) '' Ici (0 : ℝ)))))
```

The four parts are also separate theorems: `ker_prod_eq_iSup_ker` and `isCompact_closure_orbit` for semigroups, `group_ker_prod_eq_iSup_ker` and `group_isCompact_closure_orbit` for groups. The trivial case without parameters is included. `prod_apply_eq_zero_iff_exists_sum` states the equality for semigroups in explicit form, as a sum of vectors with the given periods. For groups, `group_isCompact_closure_range` gives relative compactness of the orbit over the whole line.

## Lemmas and remarks

- `lemma_2` is Lemma 2, for functions on `ℝ≥0`.
- `lemma_3` is Lemma 3. The structure `CommensurableClasses` contains the classes and a common multiple for each class, and `exists_commensurableClasses` proves that such data exist. The bounds for the periodic parts are proved on the whole line.
- `mem_iSup_ker_of_tendsto` is Remark 1: a bounded semigroup without continuity assumption, and one vector whose orbit map is continuous at zero.
- `remark_2` is the example of the shears on the plane. It computes both sides of the equality for all pairs of positive parameters. The operators are not bounded in the parameter (`shear_not_bounded`).
- `remark_3` is the example of the translations on the bounded continuous functions on the plane, with real or complex values. It proves that they are isometries, that all orbit maps are continuous for uniform convergence on compact sets, that some orbit map is not norm-continuous, and that the equality fails for the parameters $`1`$ and $`\sqrt2`$.

## Differences from the written proof

- The Banach limit in Lemma 2 and the mean ergodic projections in Step 2 are both replaced by the limit of the averages along one non-principal ultrafilter (`uMean`). Such a limit exists for sequences with totally bounded range in a Banach space. The ordinary convergence of the averages is not needed for the decomposition and is not proved.
- In Lemma 3 the limit along the ultrafilter also replaces the uniform convergence from Weyl's theorem. The lemma `uMean_eq_zero_of_irrational` proves that these limits vanish for a uniformly continuous periodic function with mean zero whose period is incommensurable with the step.
- Step 1 does not use the theorem of Arzelà and Ascoli. Lemma 3 shows that two parameters which are close modulo every common multiple give close points of the orbit, and the finite product of the circles is compact.

Part 3 of the problem of Farkas and Révész, on weaker topologies in general, is not treated, as in the written proof.
