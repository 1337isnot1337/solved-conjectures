# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3913) with Claude Opus 5.6. Claude wrote both proofs for Cinna Davis’s project.

The Lean development covers all numbered statements of [PROOF.md](PROOF.md) and [LATTICE.md](LATTICE.md). The [main module](../../lean/Conjectures/SeparablePackingConstant.lean) holds the final theorems, and its submodules are in [this folder](../../lean/Conjectures/SeparablePackingConstant). All theorems needed from the literature are either proved here or avoided. The last section lists three remarks outside the full scope of the formalization.

## Definitions

All spaces are real. The constants are the definitions `L1SumsPackingConstant.gamma` and `L1SumsPackingConstant.gammaStar` from [an earlier module](../../lean/Conjectures/L1SumsPackingConstant/Basic.lean). `gamma X` is the infimum of all $`r \gt 0`$ for which some 2-separated subset of `X` is $`r`$-dense, and `gammaStar X` is the same infimum over additive subgroups. Both take values in `ℝ≥0∞`, so an empty family of radii would give infinity.

- `ContainsC0 X`: there is a bounded linear map from Mathlib's `C₀(ℕ, ℝ)` to `X` that is bounded below, that is, an isomorphic copy of $`c_0`$.
- `IsSuperReflexive X`: every Banach space (in the universe of `X`) that is finitely representable in `X` is reflexive. Reflexive means that the canonical map into the second dual is onto.
- `IsEquivalentNorm N`, `modulus N s`, `IsUniformlyConvexNorm N`: a second norm, given as a seminorm that is equivalent to the norm of `X`, its modulus of convexity, and positivity of the modulus on $`(0,2]`$.
- `PropertyS X`: property (S) of Section 4, with the two lower limits as Mathlib's `liminf`.
- `IsFront N F`, `RankGE α T`, `cubes A`: fronts on a set of natural numbers, the statement that a tree has rank at least the ordinal `α`, and the tree of cubes in `A`. Sums over $`\{0,1\}^n`$ are written as sums of sublists.

## Final theorems

| Lean name | Statement |
|---|---|
| `theorem_1` | $`\gamma(X)\lt 2`$ for every separable normed space, of finite or infinite dimension, complete or not. |
| `theorem_1_c0` | $`\gamma(X)\le 16/9`$ if `X` is separable and its completion contains $`c_0`$. |
| `theorem_2` | $`\gamma(X)\lt 2`$ for every super-reflexive Banach space, of any density and dimension. |
| `theorem_2_modulus` | $`\gamma(X)\le 2-\Delta(1/3)/20`$ for infinite-dimensional `X` and the modulus $`\Delta`$ of any equivalent uniformly convex norm. |
| `theorem_3_separable` | $`\gamma^*(X)\lt 2`$ for every separable infinite-dimensional Banach space. |
| `theorem_3_c0` | $`\gamma^*(X)\le 16/9`$ for every separable normed space that contains $`c_0`$. |
| `theorem_3_superReflexive` | $`\gamma^*(X)\lt 2`$ for every infinite-dimensional super-reflexive Banach space. |
| `theorem_3_modulus` | $`\gamma^*(X)\le 2-\Delta(1/3)/20`$ under the hypotheses of `theorem_2_modulus`. |
| `proposition_6_1` | $`\gamma^*(C(K))=1`$ for every nonempty compact metrisable space `K`. |
| `le_gamma_lp` | $`\gamma(\ell_p)\ge2^{1-1/p}`$ for $`1\le p\lt\infty`$. |
| `exists_separable_lt_gamma` | For every $`c\lt2`$ some separable $`\ell_p`$ has $`\gamma(\ell_p)\gt c`$, so no bound below 2 holds for all separable Banach spaces. |
| `gamma_mem_Icc` | $`1\le\gamma(X)\le 2`$ for every nonzero normed space. |

**Lean excerpt**

```lean
theorem theorem_1 [TopologicalSpace.SeparableSpace X] : gamma X < 2

theorem theorem_3_separable [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hdim : ¬ FiniteDimensional ℝ X) : gammaStar X < 2

theorem theorem_3_modulus (hdim : ¬ FiniteDimensional ℝ X) {N : Seminorm ℝ X}
    (hN : IsEquivalentNorm N) (hc : IsUniformlyConvexNorm N) :
    gammaStar X ≤ ENNReal.ofReal (2 - modulus N (1 / 3) / 20)
```

## Lemmas of the written proof

- PROOF.md, Section 1: `gamma_lt_two_of_finiteDimensional` (Fact 5.15 of the source paper) and `gamma_le_completion`.
- PROOF.md, Sections 2 to 5: `lemma_2_1`, `lemma_2_2`, `lemma_3_1`, `proposition_4_1`, `lemma_4_3`, `lemma_4_4`, `proposition_4_2`, `proposition_5_1`. `lemma_3_1` keeps the lower constant of the equivalent norm, which the written proof scales to 1.
- LATTICE.md: `lattice_lemma_1`, `lattice_lemma_2`, `lattice_lemma_3`, `gammaStar_le_of_isSpread` (Section 3) and `ContainsC0.gammaStar_le` (Section 4).

## Published theorems that the written proof cites

- **Nash-Williams.** `nash_williams` is the partition theorem for families in which no member is a proper initial segment of another. The proof uses an ultrafilter.
- **Bessaga–Pełczyński.** `containsC0_of_bounded_sums` is the case that is needed: a Banach space with a sequence that is bounded away from 0 and has bounded finite subset sums contains $`c_0`$.
- **James' distortion theorem.** `IsC0Seq.james` is the version for $`c_0`$.
- **Enflo.** The renorming theorem is neither proved nor assumed. `theorem_2` and `theorem_3_superReflexive` use another argument. In a super-reflexive space the depth of separated dyadic trees in a ball is bounded, by an ultrapower and a direct proof that reflexive spaces contain no bounded infinite separated tree. This bound replaces the uniformly convex norm in the choice of displacements. The bound with $`\Delta(1/3)`$ is proved for every equivalent uniformly convex norm, but the Lean theorems do not say that a super-reflexive space has one.

## Other differences from the written proof

- The recursions are instances of two abstract ones. `gamma_le_of_choice` is for sets and is used for `proposition_4_1`. `gammaStar_le_of_choice` is for subgroups and is used for Sections 2 and 3 of LATTICE.md and for the argument with dyadic trees. The recursion for sets in Section 3 of PROOF.md is not carried out separately. Bounds for $`\gamma`$ in infinite dimension follow from those for $`\gamma^*`$, except in `proposition_4_1`, which has its own proof with the written constant.
- For spaces that contain $`c_0`$ a deterministic lemma on avoiding sign patterns replaces the random signs, and one weighted sum over the short elements of the group replaces the numbers $`K_b`$ and $`M_b`$ of LATTICE.md. `proposition_5_1` follows from the lattice version.

## Not covered

- The upper bound in $`\gamma(\ell_p)=2^{1-1/p}`$ and the fact that $`\ell_p`$ is super-reflexive for $`1\lt p\lt\infty`$. Lean proves the lower bound.
- The cited bound $`\gamma^*(X)\le 2`$ for arbitrary infinite-dimensional Banach spaces, which the proofs do not use.
- The remark on Faber–Schauder functions after Proposition 6.1.
