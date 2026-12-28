# Lean formalization: homogeneous approximation on spheres with an irrational exponent

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3714) with Claude Opus 5.6.

The theorem and all numbered statements of the [written proof](PROOF.md) are proved in Lean 4 with Mathlib, without assumed results. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

All declarations are in the namespace `KrooLAlphaSpheres`.

- `lpSphere d α` is the set $`S_\alpha`$ of points of $`\mathbb R^d`$ with $`|x_1|^\alpha+\dots+|x_d|^\alpha=1`$.
- `limitClass K` is the set $`\mathcal A`$ of functions on $`K`$ that are uniform limits, as $`n\to\infty`$, of sums $`g_n+h_n`$. Here $`g_n`$ and $`h_n`$ are real homogeneous polynomials (`MvPolynomial.IsHomogeneous`) in $`d`$ variables of degrees $`n`$ and $`n+1`$. The sequence runs over all natural numbers $`n`$.
- `commonZeros K` is the set of points of $`K`$ at which every function in `limitClass K` is zero. For $`K=S_\alpha`$ it is $`Z(S_\alpha)`$. Kroó introduces $`Z(K)`$ by the property that the limits are exactly the continuous functions that vanish on it. The theorem `eq_commonZeros_of_forall_iff` shows that `commonZeros K` is the only closed subset of $`K`$ with this property.
- `openSimplex d` is the set of points with positive coordinates of sum 1, and `pullback α g` is the function $`x\mapsto g(|x_1|^\alpha,\dots,|x_d|^\alpha)`$ on $`S_\alpha`$, set equal to zero when some coordinate is zero.

## Main theorem

For every real $`\alpha`$ with $`0\lt\alpha\lt1`$ the common zeros are exactly the points of $`S_\alpha`$ whose coordinates have product zero. The Lean statement holds for every $`d`$, so it contains the written theorem for $`d\ge2`$.

**Lean excerpt**

```lean
theorem commonZeros_lpSphere (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    commonZeros (lpSphere d α) = {x | x ∈ lpSphere d α ∧ ∏ i, x i = 0}
```

`kroo_problem_five` is the same statement with the additional hypotheses $`d\gt2`$ and `Irrational α`, as in Kroó's Problem 5.

## The other statements

| Written statement | Lean theorem | Remarks |
| --- | --- | --- |
| Proposition 1 | `pullback_mem_limitClass` | For every $`\alpha\gt0`$ and every continuous function with compact support on the open simplex. |
| Lemma 2 | `log_norm_eval_le_poisson` | For every nonzero complex polynomial. It also states that the integrand is integrable. The inequality has the hypothesis that the polynomial is not zero at the point $`x+iy`$, because Lean defines the logarithm of 0 as 0. The theorem `norm_eval_le_exp_poisson` is the exponential form. It holds for every complex polynomial and every point with nonzero imaginary part. |
| Proposition 3 | `mem_commonZeros_of_coord_eq_zero` | For $`0\lt\alpha\lt1`$. |
| Kroó's description of the limits | `mem_limitClass_iff_of_isCompact` | For every compact set $`K`$: the limits are the continuous functions on $`K`$ that are zero on `commonZeros K`. The written proof quotes this result. |

Lemma 2 is also [formula (5) in the written proof of Kroó’s lower bound for bodies with a corner](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/PROOF.md#L39-L45). The [Lean proof of that bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/FORMALIZATION.md) uses a half-disc argument instead.

Further theorems go slightly beyond the text.

- `mem_limitClass_lpSphere_iff`: for $`0\lt\alpha\lt1`$ the limits on $`S_\alpha`$ are exactly the continuous functions that are zero at all points with a zero coordinate.
- `pair_limit_eq_zero_of_coord_eq_zero`: the conclusion of Proposition 3 also holds for limits along any family of degrees that tends to infinity, for example a subsequence. By `mem_limitClass_of_tendstoUniformly` such a limit already belongs to `limitClass`.
- `commonZeros_lpSphere_two`: for $`d=2`$ the common zeros are the four points $`(\pm1,0)`$ and $`(0,\pm1)`$, as Kroó and Totik proved.

## Differences from the written proof

- **Proposition 1.** The written proof shows that one explicit sequence of polynomials converges to the given function, by a Riemann sum in $`d-1`$ variables. That convergence statement is not formalized. The Lean proof constructs, by induction on $`d`$, one limit that is positive at all points without zero coordinate. Each step uses sums over one index, written as integrals of step functions, and dominated convergence. The limits form a closed ideal in the algebra of continuous functions, by the theorem of Stone and Weierstrass. This gives all other functions in the proposition.
- **Proposition 3.** The Lean proof uses the bound from Lemma 2 and then the Schwarz lemma in place of Montel's theorem. The rescaled polynomials satisfy a Lipschitz condition at 0 with a constant that does not depend on the degree, and the limit satisfies it only if it is zero.

## Source files

- [Main file: Proposition 1, Proposition 3 and the theorem](../../lean/Conjectures/KrooLAlphaSpheres.lean)
- [Definitions and the ideal of limits](../../lean/Conjectures/KrooLAlphaSpheres/Basic.lean)
- [Sums of peaks on the unit interval](../../lean/Conjectures/KrooLAlphaSpheres/Peaks.lean)
- [Construction of a positive limit](../../lean/Conjectures/KrooLAlphaSpheres/Construction.lean)
- [Jensen's inequality in a half-plane](../../lean/Conjectures/KrooLAlphaSpheres/HalfPlane.lean)
- [Limits are zero at points with a zero coordinate](../../lean/Conjectures/KrooLAlphaSpheres/Vanishing.lean)
