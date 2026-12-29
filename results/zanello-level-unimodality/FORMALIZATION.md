# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3773) with Claude Opus 5.6.

The module [ZanelloLevelUnimodality](../../lean/Conjectures/ZanelloLevelUnimodality.lean) proves Theorems 1 and 2 of the [written proof](PROOF.md) and the answer to Zanello's Question 6. No published theorem is assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What the definitions model

The definitions of level algebras come from the module [ZanelloLevelInterval](../../lean/Conjectures/ZanelloLevelInterval/Defs.lean) and are not specific to this result.

* `IsLevelAlgebra I e` says that `I` is a homogeneous ideal of a polynomial ring over a field, that the quotient is finite-dimensional, that its piece of degree `e` is not zero, and that its socle, the set of elements killed by all variables, equals that piece.
* `hilbertFunction I j` is the dimension of the piece of degree `j`. The codimension is `hilbertFunction I 1` and the type is `hilbertFunction I e`.
* `Unimodal h` says that there is a `k` such that `h` does not decrease up to `k` and does not increase from `k` on.
* `ForcesUnimodal K r t` says that every level algebra over `K` of codimension `r` and type `t`, in any finite number of variables, has a unimodal Hilbert function.
* `P n` is the binomial coefficient `(n + 2).choose 2`, the number of monomials of degree `n` in three variables.

## Main theorems

| Lean name | Statement |
| --- | --- |
| `unimodal_of_type_le_four` | Theorem 1. Over every field, codimension at most three and type at most four force a unimodal Hilbert function. |
| `unimodal_of_codimension_le_two` | Over every field, codimension at most two forces a unimodal Hilbert function, for every type. |
| `exists_not_unimodal` | Theorem 2. Over every infinite field there are level algebras with a non-unimodal Hilbert function in codimension three for every type at least five, in codimension four for every type at least two, and in every codimension at least five for every type at least one. |
| `question_six` | Over every infinite field, four is the largest bound on the type that forces unimodality in codimension three. |
| `question_six_isLevelHilbert` | The same for level Hilbert functions given as sequences, with codimension three and last entry at most the bound. |
| `forcesUnimodal_three` | Over every field, finite fields included, type at most four forces unimodality in codimension three. |
| `forces_unimodal_iff` | Over every infinite field, codimension `r` and type `t ≥ 1` force unimodality exactly if `r ≤ 2`, or `r = 3` and `t ≤ 4`. The pair of codimension four and type one is excluded. |

**Lean excerpt**

```lean
theorem unimodal_of_type_le_four {σ : Type*} {I : Ideal (MvPolynomial σ K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) (h3 : hilbertFunction I 1 ≤ 3) (h4 : hilbertFunction I e ≤ 4) :
    Unimodal (hilbertFunction I)

theorem exists_not_unimodal (K : Type*) [Field K] [Infinite K] {r t : ℕ}
    (h : r = 3 ∧ 5 ≤ t ∨ r = 4 ∧ 2 ≤ t ∨ 5 ≤ r ∧ 1 ≤ t) :
    ∃ (I : Ideal (MvPolynomial (Fin r) K)) (e : ℕ), IsLevelAlgebra I e ∧
      hilbertFunction I 1 = r ∧ hilbertFunction I e = t ∧ ¬ Unimodal (hilbertFunction I)

theorem question_six (K : Type*) [Field K] [Infinite K] :
    IsGreatest {t₀ : ℕ | ∀ t ≤ t₀, ForcesUnimodal K 3 t} 4
```

## The examples with their entries

All of these hold over every infinite field.

* `exists_codimension_three` is Section 3.1. For `c ≥ 21` and `5 ≤ t ≤ P (3 * c) - P (2 * c) + 1` it gives a level algebra of codimension three, type `t` and socle degree `3 * c` with entry `P l - P (l - c) + P (3 * c - l)` in each degree `l` from `2 * c` to `2 * c + 3`. The first case `exists_three_five` has socle degree 63 and the entries 946, 945, 945, 946 in degrees 42 to 45.
* `exists_codimension_four` is Section 3.2 with the added variables of Section 3.3. For `c ≥ 19`, `2 ≤ t ≤ P (2 * c + 1) - P (c + 1) + 1` and every `s` it gives a level algebra of codimension `4 + s`, type `t` and socle degree `2 * c + 1`. The entry in degree `l` is `(l + 1) ^ 2 + s` for `1 ≤ l ≤ c`, and `P l - P (l - c) + P (2 * c + 1 - l) + s` for `c + 1 ≤ l ≤ c + 4`.
* `exists_codimension_five` is the type-one case of Section 3.3. For every `s` it gives a level algebra of codimension `5 + s`, type one and socle degree 16 with the entries `91 + s`, `90 + s`, `91 + s` in degrees 7, 8, 9.
* `example_isLevelVector` proves that the displayed vector of 40 entries, of codimension four, type two and socle degree 39, is the Hilbert function of a level algebra.

## Lemmas of the written proof

* Lemma 3, the special case of Green's restriction theorem, is proved as `le_finrank_of_general` for functionals and as `codimension_le` for subspaces of forms.
* The element supported at the generic point is `exists_point`. The inequalities of Sections 2.2 to 2.4 are `Tower.cokernel_ge`, `Tower.finrank_ge` and `Tower.count`, and `Tower.five_le_of_fall_rise` combines them.
* Lemma 4 is `general_rank`, with the two consequences `map_contr_eq` and `eq_zero_of_contr`. It is proved for the image of the polynomial ring in any domain.

## Differences from the written proof

* The curve is given by a parametrization into polynomials in one variable. Its Hilbert function is computed from the exponents that occur (`hilb_curve`), so the irreducibility of the equation is not needed.
* In Lemma 4 the dimension count over the algebraic closure is replaced by an argument with maps of maximal rank, which works directly over an infinite field.
* In codimension at most two the unimodality, called elementary in the written proof, is proved with the same growth lemma as in codimension three.

## What is not covered

Codimension four and type one, the Gorenstein algebras of codimension four, is not treated by the written proof or here. The remarks on earlier work are not formalized. Theorem 2 is proved over infinite fields only, as in the written proof.
