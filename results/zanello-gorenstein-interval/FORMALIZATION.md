# Lean formalization of the Gorenstein Interval Conjecture

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3920) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the proof.

The target is [Zanello’s Interval Conjecture 1.1(ii)](https://arxiv.org/pdf/0705.0806#page=3) for Hilbert functions of Gorenstein algebras. The Lean development disproves it in every socle degree from 14 on. It proves the [transfer theorem](PROOF.md) with its applications, the [case of socle degree 14](OVERLAP.md) and the [initial drop lemma](RIGIDITY.md). No published theorem is assumed.

[Lean source of the main file](../../lean/Conjectures/ZanelloGorensteinInterval.lean)

## Definitions

The [definitions](../../lean/Conjectures/ZanelloGorensteinInterval/Defs.lean) use quotients of polynomial rings directly.

* `GorensteinFourSI.IsGorenstein I d` says that $`I`$ is a homogeneous ideal of a polynomial ring, that the quotient has finite dimension over the field, that the elements annihilated by all variables form exactly its graded piece of degree $`d`$, and that this piece has dimension one.
* `IsGorensteinHilbert K d h` says that $`h`$ gives the dimensions of all graded pieces of such a quotient of a polynomial ring in finitely many variables over $`K`$.
* `IsGorensteinVector K v` is the same for a finite list, whose last position is the socle degree.
* `GorensteinIntervalProperty K d` is the conjecture over $`K`$ in socle degree $`d`$. If two Gorenstein Hilbert functions agree outside the degrees $`i`$ and $`d-i`$, every integer from the first value to the second in degree $`i`$ gives a Gorenstein Hilbert function when it is put in both degrees.
* `coeffIdeal K r t c` is the ideal (1) of the written proof, and `coeffDim r t c j` is the number $`C_j`$.
* `transferVec r t e d v` is the vector (3), with entries $`C_l+C_{d-l}+a_l`$. In a degree that belongs to both copies of $`v`$ the two entries are added.

`IsGorensteinHilbert.basic` shows that such a function starts with 1, is symmetric and vanishes above the socle degree. `IsLevelHilbert` and `IsLevelVector` are the definitions for level algebras from the [formalization of part (i)](../zanello-level-interval/FORMALIZATION.md). The theorem `isGorensteinHilbert_iff` proves that the Gorenstein Hilbert functions are the level ones whose entry in the socle degree is one.

## The counterexamples

* `exists_gap` is the main theorem. For every $`d\ge14`$ and $`m\ge1`$ there are two Gorenstein Hilbert functions of socle degree $`d`$ that agree outside the degrees $`5`$ and $`d-5`$. Exactly $`m`$ integers lie strictly between their values in these degrees, and none of them occurs with the same other entries.
* `not_gorensteinIntervalProperty` concludes that the property fails in every socle degree $`d\ge14`$, and `gorenstein_interval_conjecture_false` that the conjecture is false. `gorenstein_interval_conjecture_vector_false` states the same for finite vectors, in the wording of the source.
* `counterexample_fifteen` treats the vector of socle degree 15 built from $`(1,15,H,12,2)`$. It is a Gorenstein Hilbert function for $`H=16`$ and $`H=18`$ and not for $`H=17`$.
* `counterexample_fourteen` treats the vector of socle degree 14 built from $`(1,36,H,24,2)`$. It is a Gorenstein Hilbert function for $`H=28`$ and $`H=30`$ and not for $`H=29`$. The entries of both vectors are written out in the definitions `vecFifteen` and `vecFourteen`.

**Lean excerpt**

```lean
theorem exists_gap (K : Type*) [Field K] {d : ℕ} (hd : 14 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    ∃ h h' : ℕ → ℕ, IsGorensteinHilbert K d h ∧ IsGorensteinHilbert K d h' ∧
      (∀ j, j ≠ 5 → j ≠ d - 5 → h j = h' j) ∧ h (d - 5) = h 5 ∧ h' (d - 5) = h' 5 ∧
      h' 5 = h 5 + m + 1 ∧
      ∀ x, h 5 < x → x < h' 5 →
        ¬ IsGorensteinHilbert K d (Function.update (Function.update h 5 x) (d - 5) x)
```

## The theorems behind them

* `transfer_theorem` is the transfer theorem. For $`e\ge2`$, $`r\ge3`$, $`t\ge1`$, $`d\ge2e+7`$ and a vector $`v`$ with $`v_e=t`$, $`v_1\le r`$ and no entries above degree $`e`$, the vector (3) is a Gorenstein Hilbert function if and only if $`v`$ is a level Hilbert function.
* `transfer_theorem_overlap` is the claim for $`d=2e+6`$, where the copies of $`v`$ meet in the middle degree. It has the hypothesis (11):

```math
v_1\gt(t-1)v_{e-1}+G_e(2t).
```

* `coefficient_ring` proves that the quotient by the ideal (1) has dimension $`C_j`$ in degree $`j`$, and formula (2) for this number.
* `initial_drop_lemma` is the initial drop lemma, for every socle degree $`d\ge3`$. The number $`b_l(s)`$ is `lowCount (d - 1) l s`. The theorem `GorensteinHilbertMinima.ncard_divisors` identifies it with the number of divisors of degree $`l`$ of the first $`s`$ monomials of degree $`d-1`$ in colexicographic order.
* `contraction_observation` is the contraction observation used in the written proof of that lemma. The general linear form is one at which a certain nonzero polynomial in the coefficients does not vanish. Forms are linear functionals on the polynomials of degree $`D`$, which is the same as symmetric multilinear forms.

The gap theorem for level vectors of socle degree four, `ZanelloLevelInterval.quartic_gap_iff`, comes from the formalization of part (i).

## Scope

Lean proves both formulations of the disproof over every field. Of the 13 declarations registered for the audit, only `contraction_observation` assumes characteristic zero. Its helper `con_mem_of_maximal` uses the same hypothesis. The written proofs assume characteristic zero throughout.

The Lean proof of the initial drop lemma differs from the written one. It follows the argument for a drop in the formalization of the [minimal Gorenstein Hilbert functions](../../lean/Conjectures/GorensteinHilbertMinima/Necessity.lean) and takes a space $`W`$ of linear forms for which $`\dim W-\dim(A_1W)`$ is largest. It needs neither Green’s theorem nor general linear forms. The intermediate inequalities (1)–(3) of the written argument are therefore not separate Lean statements.

The first socle degree in which the conjecture fails is not determined, here or in the written proofs.
