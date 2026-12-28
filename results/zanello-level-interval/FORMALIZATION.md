# Lean formalization of the level Interval Conjecture

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3759) with Claude Opus 5.6.

The target is [Zanello’s Interval Conjecture 1.1(i)](https://arxiv.org/pdf/0705.0806#page=3) for Hilbert functions of level algebras. The Lean development proves every theorem of the four written proofs: the [first counterexamples](PROOF.md), the [longer quartic gaps](GAPS.md), the [failure in every higher socle degree](SOCLE.md) and the [cubic theorem](CUBIC.md). No published theorem is assumed. The cases of Macaulay’s growth theorem that the written proofs cite are proved.

[Lean source of the main file](../../lean/Conjectures/ZanelloLevelInterval.lean)

## Definitions

The [definitions](../../lean/Conjectures/ZanelloLevelInterval/Defs.lean) use quotients of polynomial rings directly.

* `IsLevelAlgebra I e` says that $`I`$ is a homogeneous ideal of a polynomial ring, that the quotient has finite dimension over the field, that its graded piece of degree $`e`$ is nonzero, and that the elements annihilated by all variables form exactly this piece.
* `IsLevelHilbert K e h` says that $`h`$ gives the dimensions of all graded pieces of such a quotient of a polynomial ring in finitely many variables over $`K`$.
* `IsLevelVector K v` is the same for a finite list, whose last position is the socle degree.
* `IntervalProperty K e` is the conjecture over $`K`$ in socle degree $`e`$. If two level Hilbert functions agree outside degree $`i`$, every integer from the first value to the second in that degree also gives a level Hilbert function.

The proofs work with spaces of forms, where a form is a linear functional on polynomials that is zero outside one degree. This is the divided-power convention of the written proofs. The theorem `isLevelHilbert_iff` proves that it describes the same Hilbert functions as the definition above.

## Results over every field

* `level_15_16_12_2`, `level_15_18_12_2` and `not_level_15_17_12_2` state that $`(1,15,16,12,2)`$ and $`(1,15,18,12,2)`$ are level and $`(1,15,17,12,2)`$ is not.
* `quartic_type_two` is the family of type two for every $`k\ge3`$.
* `quartic_gap_iff` is the quartic gap theorem. For $`k\ge3`$ and $`2\le t\lt(k+1)(k+2)/6`$, with $`n=\binom{k+1}{2}`$ and $`p=\binom{k+2}{3}-k`$, the vector $`(1,tp+k,h,p+tk,t)`$ is level exactly for the three values

```math
h=(t+1)(n-1),\qquad h=(t+1)n-t,\qquad h=(t+1)n .
```

* `exists_long_gap` gives, for every $`e\ge4`$ and every $`M`$, two level Hilbert functions of socle degree $`e`$ that agree outside degree $`e-2`$, and $`M`$ consecutive integers strictly between their values there that do not occur with the same other entries.
* `not_intervalProperty` concludes that the property fails in every socle degree $`e\ge4`$, and `interval_conjecture_false` that the conjecture is false. `interval_conjecture_vector_false` states the same for finite vectors, in the wording of the source.
* `quintic_example` states that $`(1,136,106,h,46,6)`$ is level for $`h=71`$ and $`h=76`$ and not for $`h=75`$.
* `isLevelHilbert_one_iff` and `isLevelHilbert_two_iff` list the level Hilbert functions of socle degrees one and two.

## The positive theorem

`intervalProperty_three` proves the property in socle degree three over every infinite field in which $`2\ne0`$. This includes characteristic zero, the hypothesis of the written theorem. All three entries $`r`$, $`a`$ and $`t`$ of $`(1,r,a,t)`$ are covered. The final classification is `intervalProperty_iff`.

**Lean excerpt**

```lean
theorem intervalProperty_iff [CharZero K] (e : ℕ) : IntervalProperty K e ↔ e ≤ 3
```

`intervalProperty_iff_of_two_ne_zero` is the same equivalence under the weaker hypothesis on the field.

## Scope

Socle degree three over finite fields and in characteristic two is not treated, here or in the written proofs. The Gorenstein part (ii) of the conjecture is a separate question.
