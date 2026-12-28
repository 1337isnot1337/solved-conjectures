# Lean formalization of the lower bound at corners

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3697) with Claude Opus 5.6.

The module proves the theorem of the [written proof](PROOF.md) and its two consequences, Problems 3 and 4 of Kroó's survey, without unproved hypotheses. All names below are in the namespace `KrooCornerLowerBound`.

[Lean source](../../lean/Conjectures/KrooCornerLowerBound.lean)

## Theorems

`log_lower_bound` is the main theorem. Let $`K=-K`$ be a compact convex set in $`\mathbb R^d`$ with nonempty interior, and suppose that some boundary point of $`K`$ has more than one supporting hyperplane. Then there is $`c\gt0`$, depending only on $`K`$, such that for all $`n\ge2`$ and all real homogeneous polynomials $`g`$ of degree $`n`$ and $`h`$ of degree $`n+1`$

```math
\sup_{x\in\partial K}\lvert 1-g(x)-h(x)\rvert\ge\frac{c}{\log n}.
```

**Lean excerpt**

```lean
theorem log_lower_bound {d : ℕ} (K : Set (Fin d → ℝ)) (hK : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hsymm : -K = K)
    (hcorner : HasCorner K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ g h : MvPolynomial (Fin d) ℝ,
      g.IsHomogeneous n → h.IsHomogeneous (n + 1) →
        c / Real.log n ≤ uniformError (frontier K) g h
```

The written theorem assumes $`d\ge2`$. The Lean theorem omits this assumption, but this adds nothing: for $`d\le1`$ no set has a point with two different supporting hyperplanes. `not_hasCorner_of_dim_one` proves this for $`d=1`$.

`exists_boundary_point_error` is the same bound at a single point: under the hypotheses of the main theorem some $`x\in\partial K`$ satisfies $`\lvert1-g(x)-h(x)\rvert\ge c/\log n`$.

`polytope_hasCorner` shows that the convex hull of a finite set in $`\mathbb R^d`$ with $`d\ge2`$ and nonempty interior has a boundary point with more than one supporting hyperplane. The proof takes an extreme point.

`kroo_problem_four` is the same lower bound for every polytope $`K=-K`$ with nonempty interior in dimension $`d\ge2`$. A polytope is given as the convex hull of a finite set.

`kroo_problem_three` is the lower bound on the set $`\lvert x\rvert+\lvert y\rvert=1`$ in the plane, with one absolute constant.

## Definitions

- `IsSupportingHyperplane K v H` says that $`H=\{x:l(x)=l(v)\}`$ for a nonzero continuous linear functional $`l`$ with $`l\le l(v)`$ on $`K`$.
- `HasCorner K` says that some point of the boundary of $`K`$ has two different supporting hyperplanes.
- `uniformError S g h` is the supremum of $`\lvert1-g-h\rvert`$ over the points of $`S`$. In the theorems $`S`$ is compact, so this is the uniform norm.
- Homogeneous polynomials are Mathlib's `MvPolynomial (Fin d) ℝ` with `IsHomogeneous`. The zero polynomial is homogeneous of every degree, as in the written proof.

The boundary is `frontier K` for the usual topology on `Fin d → ℝ`.

## Differences from the written proof

The reduction to one variable and the comparison of second differences follow the written proof, with other constants. Two steps are different.

- Section 2 of the written proof bounds the polynomial near the corner with Jensen's inequality in a half-plane, formula (5), and an estimate of a logarithmic integral. The Lean proof divides by an explicit function without zeros in a half-disc and uses the maximum principle. On the half-circle it uses a crude bound from the Phragmén–Lindelöf principle in Mathlib. This proof does not use formula (5).
- The Lean estimate has $`1+\log N`$ in place of $`\log N`$ and holds for every $`N\ge1`$. The compactness argument for small degrees is not needed.

## Scope

Every theorem of the written result is covered. The remark at the end of the written proof, which explains where the logarithm comes from, is not a separate theorem in Lean. As in the written result, nothing is proved about whether the order $`1/\log n`$ is attained.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
