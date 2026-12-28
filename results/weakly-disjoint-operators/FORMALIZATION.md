# Lean formalization of the answers to Questions 3.16 and 4.9

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3736) with Claude Opus 5.6.

The Lean 4 development covers both theorems of the [written proof](PROOF.md) and the closing remark of its Scope section. No published theorem is assumed. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

Sources: [main module](../../lean/Conjectures/WeaklyDisjointOperators.lean), [definitions and standard facts](../../lean/Conjectures/WeaklyDisjointOperators/Basic.lean), [Ansari's theorem](../../lean/Conjectures/WeaklyDisjointOperators/Ansari.lean) and [weighted shifts](../../lean/Conjectures/WeaklyDisjointOperators/Shifts.lean). All names below are in the namespace `WeaklyDisjointOperators`.

## Definitions

* `SeparableFrechetSpace 𝕜 X` says that $`X`$ is an infinite-dimensional separable Fréchet space over $`\mathbb R`$ or $`\mathbb C`$: a Hausdorff, first countable, complete, locally convex topological vector space. Operators are Mathlib's continuous linear maps `X →L[𝕜] X`.
* `Hypercyclic T` says that some orbit is dense. `WeaklyDisjoint T S` says that the direct sum `T.prodMap S` is hypercyclic. `MildlyMixing T` says that $`T`$ is weakly disjoint from every hypercyclic operator on a space of this kind over the same field. The spaces range over an arbitrary universe, and the theorems hold for each choice.
* `returnSet T U V` is the set of all $`n\ge 0`$ for which $`T^nU`$ meets $`V`$. `FTransitive 𝓕 T` says that all return sets of non-empty open sets are in the collection `𝓕`.
* `IsFamily`, `dual`, `ShiftInvariant`, `IsIPSet`, `differences` and `DeltaIP` follow the definitions of the source. An IP-set contains all sums over non-empty finite sets of distinct indices of a sequence in $`\mathbb N_0`$ with infinitely many non-zero terms.
* `shiftCzero 𝕜 D` and `shiftLp 𝕜 p hp D` are the backward shifts with the weights $`w_n=2^{d(n)-d(n-1)}`$, where $`d(n)`$ is the distance from $`n`$ to $`D`$. `digitSet` is the set of all finite sums of terms $`\varepsilon_i4^i`$ with $`i\ge 1`$ and $`\varepsilon_i\in\{-1,0,1\}`$.
* `IsMaximalShiftInvariantFilter 𝓕` says that `𝓕` is a proper shift-invariant filter on $`\mathbb N_0`$ and that no proper shift-invariant filter has strictly more members.

## Question 3.16

`question_3_16_czero` and `question_3_16_lp` state that the shift attached to `digitSet` is mildly mixing and not $`\Delta^*_{ip}`$-transitive, on $`c_0(\mathbb N_0)`$ and on $`\ell^p(\mathbb N_0)`$ for every $`1\le p\lt\infty`$. They also state that these spaces are infinite-dimensional separable Fréchet spaces. `question_3_16_negative` is the negation of the question, for real and for complex scalars.

**Lean excerpt**

```lean
theorem question_3_16_negative.{v} (𝕜 : Type) [RCLike 𝕜] :
    ¬ ∀ (X : Type) [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [SeparableFrechetSpace 𝕜 X]
      (T : X →L[𝕜] X), MildlyMixing.{v} T → FTransitive (dual DeltaIP) T
```

`progressions_pow` is the closing remark: if every return set of $`T`$ contains an infinite arithmetic progression, then the same is true for every power $`T^p`$ with $`p\ge 1`$. By `mildlyMixing_pow_of_progressions` all these powers are mildly mixing. `mildlyMixing_shiftCzero_pow` and `mildlyMixing_shiftLp_pow` apply this to the shifts above, so these operators do not decide Question 3.22.

## Question 4.9

`fTransitive_iff_weaklyDisjoint` proves the equivalence for every maximal shift-invariant filter. `exists_isMaximalShiftInvariantFilter` proves with Zorn's lemma that such a filter exists. Together they give the affirmative answer, with one family for real and complex scalars.

**Lean excerpt**

```lean
theorem question_4_9_affirmative.{u, v} : ∃ 𝓕 : Set (Set ℕ), IsFamily 𝓕 ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
      [SeparableFrechetSpace 𝕜 X] (T : X →L[𝕜] X), FTransitive 𝓕 T ↔
        ∀ (Y : Type v) [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [SeparableFrechetSpace 𝕜 Y]
          (S : Y →L[𝕜] Y), FTransitive 𝓕 S → WeaklyDisjoint T S
```

## Standard facts proved here

* `hypercyclic_iff` and `weaklyDisjoint_iff`: Birkhoff's transitivity theorem and the description of weak disjointness by return sets.
* `ansari`: if the orbit of $`x`$ under $`T`$ is dense, then so is its orbit under $`T^m`$ for every $`m\ge 1`$.
* `weaklyMixing_of_blowup_collapse`: the direction of the Blow up/Collapse criterion that the proof needs.
* `exists_returnSet_subset_inter`: the return sets of a weakly mixing operator form a filter base. The shift-invariance is part of the proof of `fTransitive_of_dual`.

## Differences from the written proof

The residue class that avoids the neighbourhood of `digitSet` is given explicitly as $`2\cdot 4^i`$ modulo $`4^{i+1}`$ (`exists_progression_far`), where the written proof counts classes. Step 1 of Theorem 2 uses the shift on $`c_0(\mathbb N_0)`$.

## Not covered

The comparison with compact dynamical systems is background and is not formalized. Questions 3.22 and 4.8 of the source remain open here, as in the written proof.
