# Lean formalization of the theorem on permutation-invariant lower densities

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3669) with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/PermutationInvariantLowerDensity.lean) proves the theorem of the [written proof](PROOF.md) in full, with no assumed results. It answers Fremlin's question 346Z(b) (Problem EV) negatively. All names below are in the namespace `PermutationInvariantLowerDensity`.

## Definitions

- `IsLowerDensity μ φ` contains the four properties of a lower density in the written proof and the condition that `φ E` is measurable for measurable `E`. The map `φ` is defined on all sets, but only its values on measurable sets are restricted.
- `permAct g x` is the point with the coordinates $`x(g^{-1}(i))`$.
- `InvariantUnder φ T` says that $`\varphi(TE)=T\varphi(E)`$ for every measurable set $`E`$.
- The product measure is Mathlib's `Measure.infinitePi`. The completed measure is its `completion`, whose measurable sets are the null-measurable sets of the product measure.
- `fairCoin` gives both elements of `Bool` the measure $`1/2`$.

## Main theorems

**Lean excerpt**

```lean
theorem no_invariant_lowerDensity {Z I : Type*} [MeasurableSpace Z] [Infinite I]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∃ C, MeasurableSet C ∧ 0 < ν C ∧ ν C < 1) :
    ¬ ∃ φ : Set (I → Z) → Set (I → Z),
      IsLowerDensity (Measure.infinitePi fun _ : I => ν) φ ∧
        ∀ g : Equiv.Perm I, g ^ 3 = 1 → InvariantUnder φ (permAct g)
```

This is the theorem for an arbitrary infinite index set, countable or not, and an arbitrary probability space with an event of probability strictly between 0 and 1.

- `no_invariant_lowerDensity_completion` is the same statement for the completed product measure.
- `fremlin_question` is the answer to Fremlin's question: the completed fair-coin measure on `ℕ → Bool` has no lower density that is invariant under all permutations of `ℕ`.
- `fremlin_question_borel` is the same statement without completion.

## Remarks of the written proof

- Remark 2: `IsLinearLifting.isLowerDensity` shows that a linear lifting gives a lower density. `no_invariant_linearLifting` and `no_invariant_linearLifting_completion` show that no linear lifting is invariant under all permutations $`g`$ with $`g^3=1`$. A linear lifting is written as a map on essentially bounded functions that depends only on the class of the function.
- Remark 3: `isLowerDensity_invariantCore` proves that $`\bigcap_g g\varphi_0(g^{-1}E)`$ is an invariant lower density for a countable group, if $`\varphi_0`$ is a lower density. `exists_invariant_of_countable` and `exists_invariant_of_countable_completion` apply this to permutations of the coordinates. The existence of a lower density $`\varphi_0`$ is a hypothesis of these two theorems. It is a known theorem that is not formalized here in general.
- `isLowerDensity_cellDensity` proves that every finite measure on a countably generated $`\sigma`$-algebra has a lower density. So `exists_invariant_of_countablyGenerated` proves Remark 3 without that hypothesis for countably many coordinates in a space with a countably generated $`\sigma`$-algebra.
- `exists_invariant_finite_support` gives a lower density for the completed fair-coin measure that is invariant under all permutations of `ℕ` that move only finitely many points. So the definitions can be satisfied in the setting of `fremlin_question`.

Remark 1 explains the idea of the proof and has no separate Lean statement.

## Differences from the written proof

The weights, the triples and the event $`W\gt 0`$ are the same up to the choice of names and a constant factor of $`W`$. These steps differ.

- Lemma 1 uses the set `Balanced K` in place of $`A`$. It contains the colourings for which the count of each colour at least doubles from one level to the next. This is the property that Lemma 2 needs. Chebyshev's inequality replaces Hoeffding's inequality.
- The proof that $`W`$ is not almost everywhere zero compares $`W`$ with its composition with one transposition of two coordinates.
- `exists_perm` proves Lemma 2 for each balanced colouring. The measurable choice of the permutation in the second sentence of Lemma 2 is not formalized. It is not needed, because `transfer` chooses the colours first and the values afterwards, so that the permutation is fixed when the values are chosen.
- The case $`Z=\{0,1\}`$ is a special case of the general argument and has no separate proof.
