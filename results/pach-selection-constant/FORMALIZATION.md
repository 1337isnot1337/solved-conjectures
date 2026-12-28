# Lean formalization of the bounds for Pach's selection constant

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3790) contributed the Lean formalization with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/PachSelectionConstant.lean) proves Theorem 1, Corollary 2, Lemma 3, Corollary 4, Claims 5 and 6, Remark 1 and the diagonal scaling bounds of Remark 2 under the determinant hypothesis of Lemma 3. No published theorem is assumed. The theorems of Forster and Gurvits, the Prékopa–Leindler inequality and the upper bound for the constant are proved in Lean as well. All names below are in the namespace `PachSelectionConstant`.

## Definitions

`IsPachConstant d c` is the property in Pach's theorem. For any finite sets $`X_0,\dots,X_d\subset\mathbb R^d`$ with $`n`$ elements each, there are a point $`p`$ and subsets $`Y_i\subseteq X_i`$ with at least $`cn`$ elements such that $`p`$ lies in the convex hull of $`y_0,\dots,y_d`$ for every choice of $`y_i\in Y_i`$. The number $`n`$ is arbitrary, and the sets may overlap.

`pachConstant d` is the supremum of all real numbers $`c`$ with this property. `isGreatest_pachConstant` proves that the supremum is attained, so `pachConstant d` is the constant $`c_d^{\sup}`$ of the written proof. `isPachConstant_iff` states that the property holds exactly for the numbers up to `pachConstant d`.

## Main theorems

- `theorem_one` is the explicit bound of Theorem 1, for every $`d\ge1`$:

```math
c_d^{\sup}\ \ge\ \frac{e^{-(d+1)}}{8(d+1)^2}\,\bigl(1+40(d+1)^2\bigr)^{-(d+1)}.
```

- `theorem_one_asymptotic` gives a sequence $`\varepsilon_d\to0`$ with $`c_d^{\sup}\ge e^{-(2+\varepsilon_d)d\ln d}`$ for $`d\ge2`$. `tendsto_lowerBound` states that the explicit bound itself has the rate $`e^{-(2+o(1))d\ln d}`$.
- `corollary_two` states that $`\ln(1/c_d^{\sup})=\Theta(d\ln d)`$.
- `corollary_two_limit_points` states that every limit point of $`\ln(1/c_d^{\sup})/(d\ln d)`$ lies in $`[1/2,2]`$.
- `pachConstant_le` is an explicit upper bound, for every $`d\ge1`$:

```math
c_d^{\sup}\ \le\ e^{6d}\left(\frac{\pi\ln(d+1)}{d}\right)^{d/2}.
```

- `karasev_upper_bound` gives a sequence $`\varepsilon_d\to0`$ with $`c_d^{\sup}\le e^{-(1/2-\varepsilon_d)d\ln d}`$ for $`d\ge2`$. This is the theorem of Karasev, Kynčl, Paták, Patáková and Tancer that Corollary 2 uses.

## Lemmas and remarks

- `cyclic_product_le` is Lemma 3 for complex matrices of order $`L=n+1`$, and `cyclic_product_le_of_minors` is Corollary 4.
- `claim_five` is Claim 5. The vectors $`v`$ of the written proof appear as arbitrary members of the sets $`S_i`$, so the bound holds in particular for the maxima $`A_{ji}`$.
- `exists_potential` is Claim 6 for an arbitrary nonnegative matrix in which no cycle has a product above 1.
- `exists_selection_of_measures` is Remark 1. For Borel probability measures $`\mu_0,\dots,\mu_d`$ on $`\mathbb R^d`$ with $`d\ge1`$ there are a point $`p`$ and closed sets $`Z_i`$ such that $`\mu_i(Z_i)`$ is at least the constant of Theorem 1 and $`p`$ lies in every simplex with one vertex in each $`Z_i`$.
- `exists_diagonal_scaling` is the first part of Remark 2. If $`\det(I-V\,\mathrm{diag}(\theta))\ne0`$ for all $`\theta`$ in the open unit polydisc, then some positive diagonal matrix $`S`$ makes all entries of $`S^{-1}VS`$ at most 2 in absolute value. `norm_scaled_le` gives the bound $`2L`$ for the Euclidean operator norm of a matrix of order $`L`$ with such entries, and `exists_diagonal_scaling_norm` combines the two.

## Differences from the written proof

- Lemma 3 uses the maximum modulus principle in place of mean values of logarithms.
- Corollary 4 uses the radius $`3/(5L)`$ in place of $`\ln(11/6)/L`$.
- Forster's theorem is used in an equivalent form without the linear map. For more than $`D`$ vectors in general position there are positive weights for which all leverage scores are equal (`exists_position`). It is proved by minimizing a determinant. The lower bound for mixed discriminants comes from the existing module [BapatGurvitsStability](../../lean/Conjectures/BapatGurvitsStability.lean).
- General position is reached along segments to points on the moment curve.
- The upper bound follows from an argument with Gaussian measure. All colour classes are the same grid in the unit cube. If $`p`$ is a common point, then the $`d+1`$ cones of vectors $`y`$ with $`\langle y,v-p\rangle\le0`$ for all $`v\in Y_i`$ cover the space, so one of them has Gaussian measure at least $`1/(d+1)`$. The Prékopa–Leindler inequality (`prekopa_leindler`) then bounds the size of $`Y_i`$.
- The measure version approximates each measure by grid points with multiplicities and takes limits along an ultrafilter.

## Not covered

The structured singular value is not defined in Lean. Remark 2 is stated with the determinant condition of Lemma 3.

The historical statements in the written proof are not formalized. These are the earlier lower bound of Fox, Pach and Suk, the attribution to Megretski in Remark 2, and Remark 3 on exchange cycles. Convergence of $`\ln(1/c_d^{\sup})/(d\ln d)`$ and the value of a possible limit remain open.
