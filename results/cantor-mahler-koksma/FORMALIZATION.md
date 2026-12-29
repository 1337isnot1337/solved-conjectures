# Lean formalization of the prescribed Mahler and Koksma exponents

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3854) contributed the Lean formalization with Claude Opus 5.6. The written proofs are by OpenAI Codex and Cinna Davis.

The [Lean source](../../lean/Conjectures/CantorMahlerKoksma.lean) proves the theorem and example of the [finite-degree text](PROOF.md) and the theorem and example of the [all-degree text](ALLDEGREES.md). No hypothesis stands in for a published result. All names below are in the namespace `CantorMahlerKoksma`.

## Definitions

The [definitions module](../../lean/Conjectures/CantorMahlerKoksma/Defs.lean) contains the following.

* `height P` is the largest absolute coefficient of an integer polynomial. `intMinpoly α` is the primitive integer multiple of the rational minimal polynomial of a real number, and `algHeight α` is its height.
* `wExp n ξ` and `wStar n ξ` are $`w_n(\xi)`$ and $`w_n^*(\xi)`$. They are suprema in the extended reals of the real exponents for which infinitely many integer polynomials, or real algebraic numbers, of degree at most $`n`$ satisfy the inequalities of the text.
* `eExp n ξ` and `eStar n ξ` are $`e_n(\xi)`$ and $`e_n^*(\xi)`$, with primitive irreducible polynomials and algebraic numbers of degree exactly $`n`$.
* `digitSet b A` is the set $`K`$ of sums $`\sum_{i\ge1}a_ib^{-i}`$ with digits in $`\mathcal A`$. Both general theorems assume `DigitCondition b A c`, condition (1) of the finite-degree text.
* `packingDim` is the packing dimension of a set of real numbers. It comes from the packing premeasure, with disjoint closed balls centred in the set, and from countable covers. The Hausdorff dimension is Mathlib's `dimH`.

## Finitely many degrees

`prescribed_exponents` is the theorem with the explicit condition (4). Let $`D\ge2`$, $`\Delta_1=0`$ and $`0\le\Delta_k\lt 2(k-1)/k`$ for $`2\le k\le D`$. With the parameters $`u_k,A_k,p_k,R_k`$ of the text (`uPar`, `aPar`, `pPar`, `rPar`), suppose that every $`V_i`$ with $`1\le i\le D`$ exceeds

```math
\max\left\{2D,\ \max_{1\le k\le D}\left(k-1+\frac{D A_k}{p_k}\right)\right\}.
```

Then a set $`E\subseteq K`$ of transcendental numbers satisfies

```math
\dim_{\mathrm H}E\ \ge\ \frac{\log\lvert\mathcal A\rvert}{\log b}\min_{1\le k\le D}\frac{u_k}{2R_k}\ >\ 0,
```

and every $`\xi\in E`$ has, for all $`1\le k\le D`$,

```math
\begin{aligned}
e_k^*(\xi)&=V_k, & e_k(\xi)&=V_k+\Delta_k,
\\ w_k^*(\xi)&=\max_{1\le i\le k}V_i, & w_k(\xi)&=\max_{1\le i\le k}(V_i+\Delta_i).
\end{aligned}
```

* `prescribed_exponents_of_large` has a threshold chosen before the base, the digit set and the $`V_i`$. It depends only on $`D`$ and the differences.
* `prescribed_exponents_monotone` gives $`w_k^*=V_k`$ and $`w_k=V_k+\Delta_k`$ when both lists are nondecreasing.

## The middle-third Cantor set

* `cantor_digitDiffs` and `cantor_digitCondition` show that $`c=2`$ gives $`\mathcal D=\{-1,0,1\}`$ and satisfies condition (1).
* `digitSet_eq_cantorSet` identifies the digit set with Mathlib's `cantorSet`.
* `cantor_quadratic_difference` realizes every $`w_2-w_2^*`$ in $`[0,1)`$ on a subset of positive Hausdorff dimension.
* `cantor_example` gives $`w_1=w_1^*=100`$, $`w_2^*=101`$ and $`w_2=203/2`$ on a set of transcendental numbers of dimension at least $`(\log2/\log3)/1224`$. `example_params` computes the threshold $`97`$, $`R_1=101/2`$, $`R_2=306`$ and the factor $`1/1224`$.
* `cantor_unequal` answers the existence question in Bugeaud's Problem 10.38, already in degree two. `dimH_cantor_unequal_pos` says that the transcendental points of the Cantor set with $`w_2\ne w_2^*`$ have positive Hausdorff dimension.
* `cantor_unequal_every_degree` gives one transcendental point of the Cantor set with $`w_n\ne w_n^*`$ for all $`n\ge2`$.

**Lean excerpt**

```lean
theorem cantor_unequal : ∃ ξ ∈ cantorSet, Transcendental ℚ ξ ∧ wExp 2 ξ ≠ wStar 2 ξ
```

## All degrees

`prescribed_all_degrees` is the all-degree theorem. Let $`0\lt u\le1/2`$ and $`s=\log\lvert\mathcal A\rvert/\log b`$. Suppose $`V_k\ge4096k^3/(us)`$ for all $`k\ge1`$, $`\Delta_1=0`$, and $`0\le k\Delta_k/(k-1)\lt2/(1+u)`$ for all $`k\ge2`$. Then a set $`E\subseteq K`$ of transcendental numbers has Hausdorff dimension zero and packing dimension $`s`$, and the four formulas above hold on $`E`$ in every degree $`k\ge1`$.

`cantor_all_degrees` is the example $`w_k^*=30000k^3`$ and $`w_k=30000k^3+3(k-1)/(2k)`$ on the middle-third set. It also states $`w_k^*\lt w_k`$ for $`k\ge2`$.

`radical_form_lower` in the [Hermite–Padé module](../../lean/Conjectures/CantorMahlerKoksma/HermitePade.lean) is estimate (3) of the all-degree text.

## Differences between the written and formal proofs

The statements of the theorems and examples agree with the texts. The Lean proofs differ in these steps.

* Both theorems use the algebraic numbers of the all-degree text, with the extra factor $`B=1+b^z`$. The finite-degree text has no such factor.
* The digit corrections come from one lemma on Laurent polynomials in three powers of the base.
* In all degrees the digits between stages are left free. A Borel–Cantelli argument for the uniform measure replaces the choice of retained words. The degree at stage $`j`$ is one plus the exponent of two in $`j`$, without the truncation used in the text.
* Hausdorff dimension zero follows from covers by digit prefixes at the stages of one recurring degree, not from the count of polynomial roots.
* The products of polynomials needed for $`w_n`$ are handled by the Mahler measure, not by compactness.

The numbered estimates inside the written proofs, other than estimate (3) above, have formal counterparts in the submodules only where the Lean proof needs them, and their constants and form can differ. The right endpoint $`\Delta_k=2(k-1)/k`$ is outside both the text and the formalization.
