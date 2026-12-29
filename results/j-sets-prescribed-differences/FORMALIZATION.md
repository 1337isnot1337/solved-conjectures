# Lean formalization of prescribed difference sets

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3672) with Claude Opus 5.6.

The theorems of [PROOF.md](PROOF.md) and [PATTERNS.md](PATTERNS.md) are proved in Lean 4 with Mathlib. No published theorem is assumed. Partition regularity of J-sets and of combinatorially rich sets, which the text cites, is proved here from the Hales–Jewett theorem in Mathlib.

## Definitions

All names are in the namespace `JSetsPrescribedDifferences`. A set of positive integers is a `Set ℕ` without zero.

* `diff A` is the set $`\partial A`$ of positive differences.
* `IsJSet A` and `IsCR A` are the definitions in Section 1 of the proof. Terms of sequences are numbered from zero. In `CRBound A k R` the index set lies in $`\{0,\ldots,R-1\}`$, and `IsCR A` asks for some `R` for every `k`.
* `IPStar D`, `IPrStar r D` and `Thick D` are the properties $`\mathrm{IP}^*`$, $`\mathrm{IP}_r^*`$ and thickness.
* `IsCSet A` says that $`A`$ belongs to an additive idempotent ultrafilter all of whose members are J-sets. `IsEssentialCR A` is the same with CR sets. The ultrafilters live on the natural numbers with zero. `isCSet_iff_pnat` and `isEssentialCR_iff_pnat` prove that ultrafilters on the positive integers give the same classes.
* `ContainsTranslate E c x` says that $`c+\mathrm{FS}(x)\subseteq E`$ for the integer $`c`$, and `posCompl D` is the set of positive integers outside $`D`$.
* `Light w ε A` says that $`\sum_{a\in A}w(a)`$ converges and is less than $`\varepsilon`$.
* `PatternClass D 𝒦` collects the closure properties of a collection $`\mathcal K`$ of finite sets of integers together with properties 1 and 2 of Section 1 of the pattern criterion. `ExtJ 𝒦` and `ExtCR 𝒦` are the two versions of property 3, for lists of at least one sequence.

## Theorems on prescribed differences

* `exists_isJSet_diff_eq_iff` is part 1 of the main theorem. A thick set is the difference set of a J-set if and only if it is $`\mathrm{IP}^*`$.
* `exists_isCR_diff_eq_iff` is part 2. The condition for CR sets is $`\mathrm{IP}_r^*`$ for some $`r`$.
* `exists_isCSet_diff_eq` is part 3.
* `exists_isJSet_diff_eq` and `exists_isCR_diff_eq` add $`A\subseteq D`$ and the weight bound in parts 1 and 2. Part 3 includes both. The weight is any nonnegative function tending to zero.
* `IsJSet.ipStar_diff` and `CRBound.iprStar_diff` are the necessary conditions. They need no thickness, and the second uses the bound for two sequences only.
* `HasTranslates.isJSet` and `HasTranslates.isCR` are the lemma of Section 2.
* `exists_isCSet_not_cr` is the example of Section 4. For every $`\varepsilon>0`$ there is a C-set with reciprocal sum less than $`\varepsilon`$ whose differences are exactly the positive integers outside the bands of multiples. For every $`r`$ the differences miss all nonempty subsums of some $`r`$ positive integers, and different index sets have different sums. No index bound works for two sequences.
* `exists_isJSet_not_isCR` states the answer to Question 3.5 in the semigroup of positive integers under addition.
* `exists_mul_isJSet_not_isCR` gives a set of positive integers under multiplication that passes the J-set test for every finite list of sequences and has no index bound for two sequences. It is proved directly by exponents of two, not from the published theorem cited in the source notes.

**Lean excerpt**

```lean
theorem exists_isJSet_diff_eq_iff (hD : Thick D) (h0 : 0 ∉ D) :
    (∃ A, 0 ∉ A ∧ IsJSet A ∧ diff A = D) ↔ IPStar D

theorem exists_isCR_diff_eq_iff (hD : Thick D) (h0 : 0 ∉ D) :
    (∃ A, 0 ∉ A ∧ IsCR A ∧ diff A = D) ↔ ∃ r, IPrStar r D

theorem exists_isJSet_not_isCR : ∃ A, 0 ∉ A ∧ IsJSet A ∧ ¬ IsCR A
```

## Theorems on idempotent classes

* `exists_isCSet_diff_subset_iff` and `exists_isEssentialCR_diff_subset_iff` are the two cases of the pattern criterion.
* `PatternClass.exists_isCSet` and `PatternClass.exists_isEssentialCR` give the additional properties of the constructed set. It lies in $`D`$, satisfies the weight bound, and has difference set exactly $`D`$ when $`D`$ is thick.
* `PatternClass.bounded_gaps` is the statement of Section 2 on the possible positions of a pattern.
* `shifted_sumFree` and `exists_sums_shifted` are the two properties of the set $`E`$ in Section 4. It is sum-free, and for each $`d\ge1`$ it contains $`d+\mathrm{FS}(z)`$ for some infinite sequence $`z`$.
* `exists_thick_iprStar_two` gives a thick $`\mathrm{IP}_2^*`$ set that is the difference set of a CR set, while no C-set has all its differences in it.
* `exists_isCR_no_translate` gives a CR set that contains no integer translate of any C-set.

## Differences from the written proof

* The finite unions theorem is used as an ultrafilter on finite index sets that is idempotent for disjoint unions. The uniform bound for CR sets then follows from a limit of the bad examples along an ultrafilter. This replaces the tree of colorings.
* Part 3 is deduced from the pattern criterion, applied to all finite patterns with differences in $`D`$. The separate construction in Section 3 of the proof is not formalized, but `exists_sum_notMem_widen` proves its claim that no set $`E_h`$ contains the finite sums of an infinite sequence.
* The pairs in the construction of the pattern criterion use any finite nonempty set $`P`$ of natural numbers, without the normalization to minimum zero.

## Not covered

The results concern the positive integers under addition, with one example under multiplication. General semigroups are outside the scope of the proof.

## Source

* [Main theorems](../../lean/Conjectures/JSetsPrescribedDifferences.lean)
* [Definitions](../../lean/Conjectures/JSetsPrescribedDifferences/Defs.lean)
* [Idempotent ultrafilters and finite sums](../../lean/Conjectures/JSetsPrescribedDifferences/Ultra.lean)
* [Partition regularity and the lemma on patterns](../../lean/Conjectures/JSetsPrescribedDifferences/Large.lean)
* [Sparse sets with prescribed differences](../../lean/Conjectures/JSetsPrescribedDifferences/Build.lean)
* [The pattern criterion](../../lean/Conjectures/JSetsPrescribedDifferences/Patterns.lean)
* [The two sets of forbidden differences](../../lean/Conjectures/JSetsPrescribedDifferences/Examples.lean)

From the `lean` directory, `lake build Conjectures.JSetsPrescribedDifferences` checks all of these files. The theorems listed above depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
