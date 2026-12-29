# Lean formalization of the renorming with packing constant above √2

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3806) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The written result is in [PROOF.md](PROOF.md). It answers Problem 7.4 of De Bernardi, Russo, Sezgek and Somaglia ([arXiv:2602.12934v2](https://arxiv.org/abs/2602.12934v2)). The Lean module is `HilbertRenormingPackingConstant`, with entry file [HilbertRenormingPackingConstant.lean](../../lean/Conjectures/HilbertRenormingPackingConstant.lean) and nine submodules in [HilbertRenormingPackingConstant/](../../lean/Conjectures/HilbertRenormingPackingConstant/).

Theorem 1, Lemmas 3–5, the four steps of Section 4 and the bound $`\gamma(Y\oplus_\infty H)\ge\sqrt2`$ are proved with no hypotheses beyond those of the written statements. Corollary 2 and the other statements of Section 2 are proved from two published packing bounds, which enter as explicit named hypotheses. The converse remark after Theorem 1 uses Swanepoel's theorem $`\gamma(H)\le\sqrt2`$ the same way. So the formalization is **partial**: it is complete except for these three cited published theorems.

## Definitions

- `IsSep D` says that distinct points of `D` are at norm distance at least $`2`$. `IsDenseBy r D` says that every point of the space has norm distance at most $`r`$ from some point of `D`.
- `gamma X` is the infimum of the set of $`r\gt0`$ for which `X` has a 2-separated $`r`$-dense subset, as in Section 1. The set is nonempty, since a maximal 2-separated set is 2-dense (`exists_sep_dense_two`, by Zorn's lemma), and bounded below by $`0`$. So the infimum is a genuine one.
- $`Y\oplus_\infty H`$ is the product type `Y × H`, whose Mathlib norm is the maximum of the two norms.
- $`Y`$ is a real finite-dimensional normed space (`[NormedSpace ℝ Y] [FiniteDimensional ℝ Y]`). $`H`$ is a real inner product space with `¬ FiniteDimensional ℝ H`. Completeness of $`H`$ is never used, so every statement covers all infinite-dimensional Hilbert spaces.
- $`\ell_2^n`$ is `EuclideanSpace ℝ (Fin n)`, and $`\ell_2(\kappa)`$ is `lp (fun _ : κ => ℝ) 2`.
- `MaxNormL2 S`, for a finite set `S` of coordinates, is $`\ell_2(\kappa)`$ with the norm $`\max(\lvert x'\rvert_2,\lvert x''\rvert_2)`$, where `restrictS S x` is the restriction $`x'`$ of $`x`$ to `S` and `restrictC S x` the restriction $`x''`$ to the other coordinates (`norm_toMaxNorm`). The norm is induced by the additive bijection $`x\mapsto(x',x'')`$ onto `EuclideanSpace ℝ S × lp (fun _ : Compl S => ℝ) 2`. With it `MaxNormL2 S` is a real normed space, and `toMaxNormLinear` is the identity as a linear bijection from $`\ell_2(\kappa)`$.
- `PackingDensityLE C δ`, for a 2-separated set $`C\subset\mathbb R^n`$ of centres, says that the upper density of the packing of open unit balls centred at $`C`$ is at most $`\delta`$: for every $`\varepsilon\gt0`$, for all large $`S`$, the measure of the union of the balls inside the closed ball $`B(0,S)`$ divided by the measure of $`B(0,S)`$ is at most $`\delta+\varepsilon`$. This is the $`\limsup`$ definition with the limit written out.
- `besselJ ν x` is the power series $`\sum_k(-1)^k(x/2)^{2k+\nu}/(k!\,(k+\nu)!)`$ of the Bessel function of the first kind of integer order $`\nu`$, and `besselZero ν` is the infimum of its positive zeros, that is, $`j_\nu`$. Mathlib defines the complex function `Complex.besselJ` through a hypergeometric power series. The theorem `besselJ_eq_complex` proves that it agrees with this real series at integer order and real argument. Mathlib has no results on its zeros. By `besselZero_200_isLeast` the infimum is attained for $`\nu=200`$, so it is the least positive zero of $`J_{200}`$.

## The cited theorems as hypotheses

`LevenshteinBound` is Levenshtein's bound in even dimension $`n=2\nu`$ (Cohn and Elkies, Proposition 6.1, as cited in Section 2): every packing of unit balls in $`\mathbb R^n`$ has upper density at most

```math
\frac{j_\nu^{\,n}}{(\nu!)^2\,4^n}.
```

**Lean excerpt**

```lean
def LevenshteinBound : Prop :=
  ∀ ν : ℕ, 0 < ν → ∀ C : Set (EuclideanSpace ℝ (Fin (2 * ν))), IsSep C →
    PackingDensityLE C (besselZero ν ^ (2 * ν) / (((ν ! : ℕ) : ℝ) ^ 2 * 4 ^ (2 * ν)))
```

`KabatianskyLevenshteinBound` is the Kabatiansky–Levenshtein bound $`\delta_n\le2^{-(0.5990\ldots+o(1))n}`$ in the weaker form used in Section 2: for every $`\varepsilon\gt0`$ and all large $`n`$, every packing of unit balls in $`\mathbb R^n`$ has upper density at most $`2^{-(0.599-\varepsilon)n}`$.

Swanepoel's theorem $`\gamma(H)\le\sqrt2`$ enters as the hypothesis `hSw : gamma H ≤ Real.sqrt 2` of the theorems that need it.

Neither packing bound is proved in Lean. Each would need the Delsarte or Cohn–Elkies linear programming method together with analytic facts about Bessel functions or Jacobi polynomials, which is far beyond this module.

## Theorem 1 and Remark 3

`theorem1` is Theorem 1: if $`\gamma(Y)\gt\sqrt2`$, then $`\gamma(Y\oplus_\infty H)\gt\sqrt2`$.

**Lean excerpt**

```lean
theorem theorem1 (hH : ¬ FiniteDimensional ℝ H) (hY : Real.sqrt 2 < gamma Y) :
    Real.sqrt 2 < gamma (Y × H)
```

`theorem1_uniform` is the stronger form in Remark 3: there is $`c\gt\sqrt2`$, depending only on $`Y`$, such that for every infinite-dimensional real inner product space $`H`$ (in a fixed universe) every 2-separated $`r`$-dense subset of $`Y\oplus_\infty H`$ has $`r\ge c`$. `theorem1_quantitative` is the same for one fixed $`H`$. Like the written proof, these give no explicit value of $`c`$.

The written proof argues by contradiction with a sequence of packings and $`o(1)`$ errors, and takes weak limits in Step 2. The Lean proof is finitary. It fixes one packing $`D`$ and one constant $`\varepsilon^*\gt0`$ computed from $`Y`$ alone, and runs the induction $`(\mathrm S_0)\Rightarrow\dots\Rightarrow(\mathrm S_{M+1})`$ with explicit error terms. The weak limit is replaced by a pigeonhole argument over finitely many orthonormal directions and the Gram identity.

- `lemma3` is Lemma 3: if $`0\lt R_0\lt\gamma(Y)`$, there is $`\rho\gt0`$ such that for every 2-separated $`P\subset Y`$ some point of the closed ball $`B_Y(\rho)`$ has distance greater than $`R_0`$ from every point of $`P`$. The compactness argument of the written proof is done by snapping to a finite net and taking a cluster point in a product of finite sets.
- `lemma4` is Lemma 4: if $`D\subset Y\oplus_\infty H`$ is 2-separated, $`E\subset D`$ has first components bounded by $`r`$, $`z\in H`$ and $`0\lt s\lt\sqrt2`$, then only finitely many $`(a,b)\in E`$ have $`\lvert b-z\rvert\le s`$.
- `lemma5` is Lemma 5 (climbing). For $`E`$ as in Lemma 4, $`y\in H`$, a finite-dimensional subspace $`V`$, $`0\lt\varepsilon\lt1`$ and any lower bound $`d_0`$ of $`\lvert b-y\rvert^2`$ on $`E`$, there is $`z`$ with $`z-y\perp V`$, with $`\lvert b-z\rvert^2\ge2-\varepsilon`$ for all $`(a,b)\in E`$, and with $`\lvert z-y\rvert^2\le\max(0,2-d_0)`$. Taking $`d_0=\mathrm{dist}(y,E)^2`$ gives the written statement; the form with $`d_0`$ also covers $`E=\emptyset`$.
- `card_le_M` and `le_M_of_SProp` are bound (5): $`(\mathrm S_m)`$ forces $`m\le M`$. `SProp E m λ θ` is the statement $`(\mathrm S_m)`$ for one packing, with the error in (4) written as an explicit $`\theta`$.
- `step1` is Step 1, and `step` is the induction step $`(\mathrm S_m)\Rightarrow(\mathrm S_{m+1})`$, which contains Steps 2–4.

## The bound √2 and the converse remark

`sqrt_two_le_gamma_prod` is the bound $`\gamma(Y\oplus_\infty H)\ge\sqrt2`$ at the end of Section 3. It holds for every finite-dimensional $`Y`$.

`gamma_prod_le` proves $`\gamma(Y\times H)\le\max(\gamma(Y),\gamma(H))`$ for any two normed spaces, by products of packings.

`gamma_prod_eq_sqrt_two` is the remark after Theorem 1: given Swanepoel's theorem, $`\gamma(Y)\le\sqrt2`$ implies $`\gamma(Y\oplus_\infty H)=\sqrt2`$. `sqrt_two_lt_gamma_prod_iff` combines the two, so $`\gamma(Y\oplus_\infty H)\gt\sqrt2`$ if and only if $`\gamma(Y)\gt\sqrt2`$. Only its forward direction uses Swanepoel's theorem.

## Section 2 and Corollary 2

- `one_le_density_mul_pow` is the volume argument of Section 2: if $`D\subset\mathbb R^n`$ is 2-separated and $`r`$-dense and its packing density is at most $`\delta`$, then $`r^{-n}\le\delta`$. `density_le_gamma` deduces $`\gamma(\ell_2^n)\ge\delta^{-1/n}`$ when every packing has density at most $`\delta\gt0`$. Both are unconditional.
- `besselZero_200_lt` proves $`j_{200}\lt423/2`$. The value $`J_{200}(423/2)\lt0`$ (`besselJ_q_neg`) comes from the first 167 terms of the series, evaluated exactly in integers by the kernel (`decide +kernel`), and an alternating-series bound for the tail. Together with $`J_{200}(2)\gt0`$ (`besselJ_two_pos`) the intermediate value theorem gives a zero in $`(2,423/2)`$. The written proof instead uses positivity of $`J_{200}`$ on $`(0,j_{200})`$; both give the same bound.
- `levenshtein_numeric` is the inequality $`(423/2)^{400}\cdot2^{200}\lt(200!)^2\cdot4^{400}`$, and `levenshtein_bound_lt` deduces that Levenshtein's bound for $`n=400`$ is below $`2^{-200}`$. These are the two inequalities that [check.py](check.py) checks; here the kernel checks them.
- `sqrt_two_lt_gamma_euclidean_400` proves $`\gamma(\ell_2^{400})\gt\sqrt2`$ from `LevenshteinBound`.
- `eventually_rpow_le_gamma_euclidean` proves from `KabatianskyLevenshteinBound` that for every $`\varepsilon\gt0`$ and all large $`n`$, $`\gamma(\ell_2^n)\ge2^{0.599-\varepsilon}`$, which is the statement $`\liminf_n\gamma(\ell_2^n)\ge2^{0.599}`$. `one_point_five_one_lt_rpow` proves $`2^{0.598}\gt1.51`$, and `eventually_gamma_euclidean_gt` deduces $`\gamma(\ell_2^n)\gt1.51`$ for all large $`n`$.
- `corollary2` is Corollary 2 in the form $`\gamma(\ell_2^{400}\oplus_\infty H)\gt\sqrt2`$ for every infinite-dimensional real inner product space $`H`$, from `LevenshteinBound`.
- `corollary2_lp` is Corollary 2 as written: for an infinite index type $`\kappa`$ and a set `S` of $`400`$ coordinates, $`\ell_2(\kappa)`$ with the norm $`\max(\lvert x'\rvert_2,\lvert x''\rvert_2)`$ has $`\gamma\gt\sqrt2`$, from `LevenshteinBound`. `corollary2_l2` is the case $`\kappa=\mathbb N`$ with the first $`400`$ coordinates, the case that answers Problem 7.4. The proof identifies the space isometrically with $`\ell_2(S)\oplus_\infty\ell_2(\kappa\setminus S)`$ (`maxNormEquiv`) and uses that $`\gamma`$ is invariant under such isometries (`gamma_eq_of_addEquiv`).

**Lean excerpt**

```lean
theorem corollary2_lp {κ : Type*} [Infinite κ] (S : Finset κ) (hS : S.card = 400)
    (hL : LevenshteinBound) : Real.sqrt 2 < gamma (MaxNormL2 S)
```

- `problem_7_4` states the answer to Problem 7.4 from `LevenshteinBound`: there are a real normed space $`X`$ with $`\gamma(X)\gt\sqrt2`$ and a linear bijection $`e:\ell_2\to X`$ with $`\lvert x\rvert_2/\sqrt2\le\lVert e(x)\rVert\le\lvert x\rvert_2`$ for all $`x`$.
- `corollary2_lp_eventually` is Corollary 2 for all large $`n`$, from `KabatianskyLevenshteinBound`. The threshold does not depend on $`\kappa`$, in a fixed universe, or on the chosen coordinates. `corollary2_lp_of_gamma` is the same for any $`n`$ with $`\gamma(\ell_2^n)\gt\sqrt2`$, without further hypotheses.
- `norm_toMaxNorm_equiv` is Remark 4: $`\lvert x\rvert_2/\sqrt2\le\max(\lvert x'\rvert_2,\lvert x''\rvert_2)\le\lvert x\rvert_2`$, so the new norm is equivalent to the Hilbert norm. It holds for every finite set `S`.
- `gamma_prod_le_gamma_euclidean` is the last sentence of Remark 3: given Swanepoel's theorem and $`\gamma(\ell_2^n)\gt\sqrt2`$, $`\gamma(\ell_2^n\oplus_\infty H)\le\gamma(\ell_2^n)`$.

## What is not covered

- Levenshtein's bound, the Kabatiansky–Levenshtein bound and Swanepoel's theorem are not proved; they are the hypotheses described above.
- Remarks 1 and 2 describe the proof and are not formal statements.

## Checks

The module builds with `lake build Conjectures.HilbertRenormingPackingConstant` under the pinned toolchain, with warnings treated as errors. Every theorem above depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The exact integer evaluations use `decide +kernel`, not `native_decide`.
