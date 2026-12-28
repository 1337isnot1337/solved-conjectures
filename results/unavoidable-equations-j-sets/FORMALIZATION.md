# Lean formalization of the criterion for unavoidable equations in J-sets

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3770) with Claude Opus 5.6.

All numbered statements of the [written proof](PROOF.md) are formalized, without unproved hypotheses: the criterion, Lemmas 1 and 2, the ultrafilter step, and the answers to Questions 20, 21 and 22 of Goswami, Luperi Baglini and Patra. The main statements are in [the Lean module](../../lean/Conjectures/UnavoidableEquationsJSets.lean), in the namespace `UnavoidableEquationsJSets`.

## Definitions

[Definitions](../../lean/Conjectures/UnavoidableEquationsJSets/Defs.lean). A set of positive integers is a term `A : Set ℕ` with the hypothesis that all its elements are positive. Sequences are functions on `ℕ`, so their terms are numbered from zero. A degree bound `d` lies in `ℕ∞`, and `⊤` means no bound.

| Lean name | Meaning |
| --- | --- |
| `Solves R A` | `A` contains $`x_0,\ldots,x_s`$, not all equal, with $`R(x_1-x_0,\ldots,x_s-x_0)=0`$, where the differences are integers |
| `Curve R d` | `R` vanishes identically on a nonzero tuple of rational polynomials that vanish at zero and have degree at most `d` |
| `IsJd d A` | the condition $`J(d)`$: tests by finitely many sequences of positive integers and a finite nonempty family of nonzero polynomials with nonnegative integer coefficients, zero constant term and degree at most `d` |
| `IsJdZero d A` | the same with the zero polynomial allowed |
| `IsUd d A` | the condition $`U(d)`$: integer sequences, integer polynomials including zero, and an index set bounded in terms of `A`, the number of sequences and the polynomials |
| `IsPPRich A`, `IsPPRichZero A`, `IsPPRichInt A` | the PP-rich condition, the version with the zero polynomial allowed, and the version with signed coefficients |
| `IsPolyCSet A` | `A` belongs to an additive idempotent ultrafilter all of whose members are polynomial J-sets, that is, satisfy `IsJd ⊤` |

The predicates `IsJSet`, `IsCR` (combinatorially rich), `IsCSet`, `IsEssentialCR` and `Essential` are those of [the module on prescribed differences](../../lean/Conjectures/JSetsPrescribedDifferences/Defs.lean). `Essential L A` says that `A` belongs to an additive idempotent ultrafilter all of whose members satisfy `L`.

The following results connect the definitions.

* `isJd_one_iff`: $`J(1)`$ is the J-set condition. `isUd_one_iff`: $`U(1)`$ is combinatorial richness.
* `IsUd.isJdZero` and `IsJdZero.isJd`: $`U(d)`$ implies $`J(d)`$, with or without the zero polynomial.
* `IsJd.isJSet` and `IsJd.isPPRich`: a polynomial J-set is a J-set and is PP-rich. `IsPolyCSet.isCSet`: a polynomial C-set is a C-set.
* `IsPPRich.isPPRichInt`, `IsPPRichInt.isPPRichZero` and `IsPPRichZero.isPPRich`: the three PP-rich conditions are equivalent.
* `isJdZero_top_iff`: with the zero polynomial allowed, the polynomial J-sets are those of the module `PolynomialJSets`.

## The criterion

**Lean excerpt**

```lean
theorem criterion (R : MvPolynomial (Fin s) ℤ) {d : ℕ∞} (hd : 1 ≤ d) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsJd d A → Solves R A) ↔ Curve R d

theorem criterion_isJSet (R : MvPolynomial (Fin s) ℤ) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsJSet A → Solves R A) ↔ Curve R 1

theorem criterion_isPPRich (R : MvPolynomial (Fin s) ℤ) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsPPRich A → Solves R A) ↔ Curve R ⊤

theorem exists_avoiding (hd : 1 ≤ d) (hR : ¬ Curve R d) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ ¬ Solves R A ∧ Essential (IsUd d) A
```

The written theorem assumes $`s\ge1`$. The Lean statements also allow $`s=0`$, where there are neither solutions nor curves.

* `criterion_zero` and `criterion_isPPRichZero` are the versions with the zero polynomial allowed in the tests.
* `criterion_system` is the version for the common solutions of finitely many equations.
* `curve_one_iff` says that a curve of degree at most one amounts to a rational line through the origin on which `R` vanishes.
* `curve_powEq_iff` says that $`Y_2-Y_1^n`$ with $`n\ge1`$ vanishes on a curve of degree at most `d` exactly when $`n\le d`$. `exists_isUd_not_isJd_succ` deduces that for every finite $`d\ge1`$ some set essential for $`U(d)`$ fails $`J(d+1)`$.

## The three questions

**Lean excerpt**

```lean
theorem questions_20_21 : ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
    (∀ b t : ℕ, 1 ≤ t → ¬ (b ∈ A ∧ b + t ∈ A ∧ b + t ^ 2 ∈ A)) ∧
    IsJSet A ∧ IsCR A ∧ IsCSet A ∧ IsEssentialCR A ∧
    ¬ ParabolaTest A ∧ ¬ IsPPRich A ∧ ¬ IsJd ⊤ A ∧ ¬ IsPolyCSet A

theorem question_22 : ∃ (A : Set ℕ) (x : ℕ → ℕ), (∀ a ∈ A, 0 < a) ∧ (∀ i, 0 < x i) ∧
    IsPPRich A ∧ Essential IsPPRich A ∧
    (∀ I : Finset ℕ, I.Nonempty → ∑ i ∈ I, x i ∉ diff A) ∧
    (∀ H, ¬ Passes A (twoColumns x) H) ∧ ¬ IsJSet A
```

`ParabolaTest` is the PP-rich test by $`X,2X,X+X^2`$. `diff A` is the set of positive differences of elements of `A`. `Passes A f H` says that the nonempty index set `H` works for the family `f` with some positive shift, and `twoColumns x` consists of the constant sequence one and the sequence $`1+x_i`$. The set in `questions_20_21` is a C-set that is not a polynomial C-set, which disproves the inclusion discussed in Section 1 of the written proof.

## Where the steps are proved

* [Basic relations and sufficiency](../../lean/Conjectures/UnavoidableEquationsJSets/Basic.lean): `Curve.solves` and `Curve.solves_of_isPPRich`.
* [Lemma 1](../../lean/Conjectures/UnavoidableEquationsJSets/Variety.lean): `exists_admissible_sum`. It has an additional conclusion, that the entries of the chosen vector sum are divisible by a given positive integer. This replaces the choice of subintervals with sums divisible by $`M`$ in Section 6. The passage from infinite to finite uses an ultrafilter that is idempotent for unions instead of the finite unions theorem.
* [Lemma 2](../../lean/Conjectures/UnavoidableEquationsJSets/Coloring.lean): `exists_family_for_colorings`. The cited theorem of Bergelson, Johnson and Moreira is not assumed. The proof uses the polynomial van der Waerden theorem `PolynomialJSets.poly_vdw`, which is proved in [an existing module](../../lean/Conjectures/PolynomialJSets/VanDerWaerden.lean). A projection to the degrees from one to the bound gives the degree condition.
* [The construction and the ultrafilter step](../../lean/Conjectures/UnavoidableEquationsJSets/Build.lean): `FarClass.exists_essential` treats Section 5 for any class of finite patterns in which distant translates can be joined, and `exists_idempotent_of_colorings` is the statement of Section 7.
* [The modulus and the passage to a color class](../../lean/Conjectures/UnavoidableEquationsJSets/Avoid.lean): `exists_goodModulus`, `farClass_admClass` and `detects_admClass`.
* [Section 8](../../lean/Conjectures/UnavoidableEquationsJSets/Gaps.lean): `exists_isPPRich_gap`. The partition regularity of PP-rich sets, cited in the written proof, is proved here as `IsPPRichInt.split` from an existing formal pattern theorem.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Further statements

* `olderSet_long_progressions` and `not_isPPRich_olderSet` treat the older example of the [source comparison](AUDIT.md). It contains arbitrarily long arithmetic progressions and is not PP-rich.
* `criterion_shiftZero` shows that the criterion does not change if the tests may also use the shift zero.

The formalization does not address the literature comparison or the novelty of the results.
