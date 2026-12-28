# Lean formalization of the first half of a level Hilbert function

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3769) with Claude Opus 5.6.

The [Lean source](../../lean/Conjectures/ZanelloLevelFirstHalf.lean) proves both theorems of the [written proof](PROOF.md), its Lemma 1 and the example on the [result page](README.md). All statements hold for every type, and Theorems 1 and 2 hold over every field. No published theorem is assumed. All names below are in the namespace `ZanelloLevelFirstHalf`.

## Definitions

* A standard graded algebra is the quotient of a polynomial ring in finitely many variables by a homogeneous ideal `I`.
* `ZanelloLevelInterval.IsLevelAlgebra I e` says that the quotient by `I` has finite dimension, that its piece of degree `e` is not zero, and that this piece is the socle. The socle consists of the elements annihilated by all variables. `isLevelAlgebra_of_multiples` shows that the definition in the written proof implies this one.
* `ZanelloLevelInterval.IsLevelHilbert K e h` says that `h` is the Hilbert function of a level algebra of socle degree `e` over the field `K`. The number of variables is arbitrary, and the codimension of the algebra is `h 1`.
* `firstDiff h l` is the integer $`h_l-h_{l-1}`$ for $`l\ge1`$ and $`h_0`$ for $`l=0`$.
* `IsOSequence δ m` says that $`\delta_0,\ldots,\delta_m`$ count the monomials of degrees $`0,\ldots,m`$ in a finite set of monomials closed under divisors. For the differences of a level Hilbert function with $`h_1\le3`$ the first term is $`h_0=1`$ by `IsLevelHilbert.zero`.
* `growth l a` is the bound in Macaulay's theorem, defined from the binomial expansion of `a` in degree `l`.

## Theorems

**Theorem 1.** `finrank_le_finrank_gradedPiece_mul` treats a level quotient of $`K[x,y,z]`$ of socle degree $`e`$. If $`2i+t\le e`$ and $`U`$ is a subspace of the piece of degree $`i`$, then
```math
 \dim S_tU\ge\dim U.
```
In Lean $`S_tU`$ is the product of the piece of degree $`t`$ with $`U`$ inside the algebra.

**Theorem 2, first part.** `IsLevelHilbert.le_of_add_le` proves $`h_i\le h_j`$ for $`i\le j\le e-i`$ if $`h`$ is the Hilbert function of a level algebra of socle degree $`e`$ and $`h_1\le3`$. The case $`j=e-i`$ is `IsLevelHilbert.flawless`.

**Theorem 2, second part.** `IsLevelHilbert.isOSequence_firstDiff` proves under the same hypotheses that the first differences of $`h`$ form an O-sequence through degree $`\lfloor(e+1)/2\rfloor`$. Its consequence `IsLevelHilbert.firstDiff_le_growth` states the numerical form of this. The differences $`\delta_l`$ are nonnegative and $`\delta_{l+1}`$ is at most the bound in Macaulay's theorem for $`\delta_l`$ in degree $`l`$, for $`1\le l`$ and $`l+1\le\lfloor(e+1)/2\rfloor`$.

**Lemma 1.** `exists_common_factor_of_growth` gives the common factor $`p`$ of degree $`s`$ and the bound on the dimension of $`J_i/(J_i\cap pS_{i-s})`$. The ground field is infinite here. The written proof assumes that it is algebraically closed.

**Example.** `exists_orderIdeal_example` gives a set of monomials in three variables closed under divisors with $`1,3,6,9,10,11,13`$ members of degrees $`0,\ldots,6`$. So Macaulay's theorem allows this start. `not_isLevelHilbert_example` proves that no level algebra of codimension at most three and socle degree at least $`11`$ has a Hilbert function that starts this way. The reason is `cnt_six_le`: a set of monomials closed under divisors with one member of degree five has at most one member of degree six.

**Lean excerpt**

```lean
theorem finrank_le_finrank_gradedPiece_mul {I : Ideal (MvPolynomial (Fin 3) K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) {i t : ℕ} (h : 2 * i + t ≤ e)
    (U : Submodule K (MvPolynomial (Fin 3) K ⧸ I)) (hU : U ≤ gradedPiece I i) :
    finrank K U ≤ finrank K ↥(gradedPiece I t * U)

theorem IsLevelHilbert.isOSequence_firstDiff {e : ℕ} {h : ℕ → ℕ} (hh : IsLevelHilbert K e h)
    (h3 : h 1 ≤ 3) : IsOSequence (firstDiff h) ((e + 1) / 2)
```

## Differences from the written proof

* Theorem 1 is first proved for Gorenstein algebras over an infinite field. These are given by a form of the dual space, as in the [formalization on the interval conjecture](../zanello-level-interval/FORMALIZATION.md). An extension of the field gives every field.
* The induction does not pass to an algebra with $`A_i=S_i`$. It carries the space of forms of degree $`i`$ that vanish in $`A`$ through the count instead.
* The existence of a linear form with noncommuting coefficients that multiplies injectively, which the written proof takes from the literature on free skew fields, is proved in the [formalization on Gorenstein Hilbert functions](../../lean/Conjectures/GorensteinHilbertMinima/NcRank.lean) and used from there. The same holds for Macaulay's bound for sets of monomials.
* A level algebra with $`h_1\le3`$ in any number of variables is shown to be a quotient of $`K[x,y,z]`$ in `exists_three_variables`.

The computer check on examples in the [audit](AUDIT.md) is not part of the proof and is not formalized. The remarks on the Lefschetz properties are not formalized either.
