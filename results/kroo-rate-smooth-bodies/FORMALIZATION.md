# Lean formalization of the rate on smooth convex bodies

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3751) with Claude Opus 5.6.

The Lean development proves the theorem of the [written proof](PROOF.md) in full, without assumed results. It also proves that the order $`1/n`$ is optimal, for which the written proof quotes a theorem of S. Bernstein. The main file is [KrooRateSmoothBodies.lean](../../lean/Conjectures/KrooRateSmoothBodies.lean). All names below are in the namespace `KrooRateSmoothBodies`.

## Statements

`homogeneous_approximation_rate_supNorm` is the theorem. Let $`K=-K`$ be a compact convex set in $`\mathbb R^d`$ with nonempty interior and a boundary of class $`C^{1,1}`$. There is a constant $`C\gt 0`$, chosen before the function and the degree, such that for every function $`f`$ that is Lipschitz on $`\partial K`$ and every $`n\ge1`$ there are homogeneous polynomials $`h`$ and $`g`$ of degrees $`n`$ and $`n+1`$ with

```math
\sup_{\partial K}|f-h-g|\le\frac Cn\left(\sup_{\partial K}|f|+\mathop{\mathrm{Lip}}(f)\right).
```

**Lean excerpt**

```lean
theorem homogeneous_approximation_rate_supNorm {K : Set (EuclideanSpace ℝ (Fin d))}
    (hc : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hsymm : -K = K)
    (hK : HasC11Boundary K) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      (∃ l : ℝ≥0, LipschitzOnWith l f (frontier K)) → ∀ n : ℕ, 1 ≤ n →
      ∃ h g : MvPolynomial (Fin d) ℝ, h.IsHomogeneous n ∧ g.IsHomogeneous (n + 1) ∧
        supNorm (frontier K) (fun x ↦ f x - MvPolynomial.eval (fun i ↦ x i) h -
          MvPolynomial.eval (fun i ↦ x i) g) ≤
        C / n * (supNorm (frontier K) f + lipConst (frontier K) f)
```

- `homogeneous_approximation_rate` is the same theorem with an arbitrary bound for $`|f|`$ and an arbitrary Lipschitz constant in place of the two smallest ones.
- `kroo_problem_two` is Problem 2 as Kroó states it. If the boundary is of class $`C^2`$ and $`f`$ is Lipschitz on it, there are sequences of homogeneous polynomials of degrees $`n`$ and $`n+1`$ with an error $`O(1/n)`$ in the supremum norm.
- `HasC2Boundary.hasC11Boundary` shows that a boundary of class $`C^2`$ is of class $`C^{1,1}`$.
- `rate_optimal` treats the closed Euclidean unit ball in each dimension $`d\ge2`$. The ball satisfies all hypotheses, the function $`\lvert x_1\rvert`$ (`|x 0|` in Lean) is Lipschitz with constant 1 on the sphere, and for every $`n\ge1`$ and all homogeneous $`h`$ and $`g`$ of degrees $`n`$ and $`n+1`$ the error on the sphere is at least $`1/(48n)`$.

## Definitions

- `HasC11Boundary K`: each boundary point has a neighbourhood on which $`K`$ is the set where $`g\le0`$, for a differentiable function $`g`$ whose derivative is Lipschitz there and not zero at the point.
- `HasC2Boundary K`: the same with a function that is $`C^2`$ near the point.
- As a test, `not_hasC11Boundary_square` shows that a square does not have a $`C^{1,1}`$ boundary.
- `supNorm S f` is the supremum of $`|f|`$ on $`S`$, and `lipConst S f` is the infimum of the Lipschitz constants of $`f`$ on $`S`$. The lemma `lipschitzOnWith_lipConst` shows that this infimum is attained when $`f`$ is Lipschitz on $`S`$.
- Functions are defined on the whole space, but only their values on the boundary matter. Norms and Lipschitz constants are Euclidean.

The written proof assumes $`d\ge2`$. The Lean theorem has no condition on $`d`$.

## Differences from the written proof

The kernel is the one of the written proof up to the choice of the exponents. The remaining changes make the argument shorter to formalize.

- The operator integrates over the shell $`\tfrac12\le p(z)\le\tfrac32`$, where $`p`$ is the gauge of $`K`$, and not over the boundary. The function $`f`$ is extended by $`f(z/p(z))`$, and $`x-ay`$ is replaced by $`x-az`$ with $`a=\nu(z/p(z))\cdot x`$. The comparison integral is then over the whole space and does not depend on $`x`$, by translation invariance. No surface measure and no tangent graphs are needed.
- The estimate $`1-\nu(y)\cdot x\le L|x-y|^2`$ for boundary points comes directly from the local functions $`g`$.
- A bound for differences of the one-variable kernel replaces the bound (3) for its derivative.
- The estimate for the part far from $`x`$ and $`-x`$ is explicit and does not use a compactness argument.
- For the optimality, an alternating sum over equally spaced points with weights from the Fejér kernel vanishes on trigonometric polynomials of degree at most $`n+1`$, but not on $`|\sin\theta|`$. This replaces the theorem of Bernstein.

## Files

- [Chebyshev.lean](../../lean/Conjectures/KrooRateSmoothBodies/Chebyshev.lean): the one-variable kernel and its bounds.
- [Boundary.lean](../../lean/Conjectures/KrooRateSmoothBodies/Boundary.lean): the two classes of boundaries and the normal functionals.
- [Kernel.lean](../../lean/Conjectures/KrooRateSmoothBodies/Kernel.lean): the kernel and its bound on the whole shell.
- [Near.lean](../../lean/Conjectures/KrooRateSmoothBodies/Near.lean): the comparison with a radial function.
- [Integral.lean](../../lean/Conjectures/KrooRateSmoothBodies/Integral.lean): the integral operator and its error.
- [Homogeneous.lean](../../lean/Conjectures/KrooRateSmoothBodies/Homogeneous.lean): the operator has values in the homogeneous polynomials.
- [Sharp.lean](../../lean/Conjectures/KrooRateSmoothBodies/Sharp.lean): the lower bound on the sphere.

## Scope

The development covers the theorem and the remark on the optimal order. The history of the problem, the earlier bound with a logarithmic factor and the numerical checks are not part of it. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
