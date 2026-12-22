# Lean formalization of the Arista–Rivero uniqueness theorem

[Lean source](../../lean/Conjectures/AristaRiveroUniqueness.lean) · [Written proof](proof.md) · [Result page](README.md)

The module proves the whole theorem of the [written proof](proof.md): existence, uniqueness, the answer to the original density question and the stability estimate. No step is assumed. All names below are in the namespace `AristaRiveroUniqueness`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What the definitions model

- `IsLevyProcess X P` is a real Lévy process on a probability space, with times in the nonnegative reals. The variables $`X_t`$ are measurable, $`X_0=0`$ almost surely, the increments are independent (`HasIndepIncrements` of Mathlib) and stationary, and almost every path is right-continuous with left limits (`IsCadlag` of Mathlib). Joint measurability in time and sample point is not a hypothesis. It is derived from right continuity, up to a null set, in `aemeasurable_uncurry`.
- `IsLifetime ζ X q P` says that $`\zeta`$ is a measurable $`[0,\infty]`$-valued variable, independent of the whole process, with law `lifetimeLaw q`. This law is the exponential law of rate $q$ (`expMeasure` of Mathlib) for $`q\gt 0`$ and the point mass at $`\infty`$ for $q=0$. So one definition covers the killed and the unkilled case.
- `expFunctional X ζ` is $`I=\int_0^\zeta e^{X_s}\,ds`$ as a lower Lebesgue integral, so it can be infinite. `expFunctionalLaw X ζ P` is its law on the real line. The value $`\infty`$ would be sent to 0 there, and the law is used only when $I$ is finite almost surely.
- `potential X ζ P` is the potential measure $U$. The theorem `potential_apply` proves $`U(B)=\mathbb E\int_0^\zeta \mathbf 1_{\{X_s\in B\}}\,ds`$ for Borel $B$. The measure may be infinite.
- `IsPositiveLaw μ` says that $`\mu`$ is a probability measure on the real line with no mass on $`(-\infty,0]`$.
- `RenewalEquation U μ g` is equation (2) for one test function $g$, and `expTest z` is $`g(t)=ze^{-zt}`$.
- `IsPositiveDensity k` says that $k$ is a real Borel function, nonnegative on $`(0,\infty)`$, with integral 1 there. Its values elsewhere play no role.
- `DensityEquation U k` is equation (1) for almost every $`t\gt 0`$. Both sides are lower Lebesgue integrals, and the right side may be infinite a priori.

## Main theorems

In all of them $X$ is a Lévy process and $`\zeta`$ is a lifetime of rate $`q\ge 0`$ as above.

- `renewalEquation_law`: if $I$ is finite almost surely, its law satisfies (2) for every nonnegative Borel $g$.
- `law_eq_of_renewalEquation`: if a probability measure $`\mu`$ on $`(0,\infty)`$ satisfies (2) for $`g(t)=ze^{-zt}`$ and every $`z\gt 0`$, then $I$ is finite almost surely and $`\mu`$ is its law.
- `renewalEquation_iff`, `exists_solution_iff`, `existsUnique_solution`: a probability solution of (2) for all $g$ exists exactly when $I$ is finite almost surely, and then it is unique.
- `densityEquation_iff_renewalEquation`: for a probability density, (1) is equivalent to (2) for all nonnegative Borel $g$. This holds for every s-finite measure $U$ on the line.
- `densityEquation_iff_law`: a probability density solves (1) exactly when $I$ is finite almost surely and has this density.
- `densityEquation_unique`: two probability densities that solve (1) agree almost everywhere on $`(0,\infty)`$, with or without killing.
- `densityEquation_unique_unkilled`: the same statement for the constant lifetime $`\infty`$.

**Lean excerpt**

```lean
theorem densityEquation_unique (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {k₁ k₂ : ℝ → ℝ} (hk₁ : IsPositiveDensity k₁) (hk₂ : IsPositiveDensity k₂)
    (h₁ : DensityEquation (potential X ζ P) k₁) (h₂ : DensityEquation (potential X ζ P) k₂) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), k₁ t = k₂ t
```

## Stability

For a candidate probability law on $`(0,\infty)`$ with Laplace transform $f$, `residual` is
```math
 D(z)=f(z)+\mathbb E\int_0^\zeta r_s f(r_s)\,ds-1,\qquad r_s=ze^{X_s}.
```
The hypothesis is that the expected integral is finite for every $`z\gt 0`$.

- `stability_formula` proves, for every $`z\gt 0`$, with $`A_s=\int_0^s r_u\,du`$ and $`e^{-z\infty}=0`$,
```math
 f(z)-\mathbb E e^{-zI}=D(z)-\mathbb E\int_0^\zeta r_s e^{-A_s}D(r_s)\,ds .
```
- `stability`: if moreover $`|D(z)|\le\varepsilon`$ for every $`z\gt 0`$, then the left side is at most $`2\varepsilon`$ in absolute value for every $`z\gt 0`$.
- `stability_density`: the same bound holds for a probability density $k$ if, for almost every $`t\gt 0`$, the right side of (1) is finite and the two sides of (1) differ by at most $`\varepsilon`$.

## Relation to the published conjecture

Arista and Rivero ask whether two probability densities that solve (1) agree almost everywhere, for a Lévy process that is killed at an independent exponential time or is unkilled and drifts to minus infinity. `densityEquation_unique` covers both settings, and `densityEquation_unique_unkilled` is the unkilled case on its own. Neither theorem assumes a drift to minus infinity. A solution forces $I$ to be finite almost surely, by `densityEquation_iff_law`. The known equivalence of this finiteness with drift to minus infinity in the unkilled case is not formalized and not used.

## Differences from the written argument

- The Markov property is proved at a fixed time only. `IsLevyProcess.indepFun_stop_shift` gives independence of the increments after $s$ from the path stopped at $s$, and `IsLevyProcess.map_shift` says that these increments have the law of the process. Equation (4) appears inside expectations (`pot_markov`), so no conditional expectation occurs.
- The cancellation around (5) is written as one identity between sums of nonnegative terms (`pot_cancel`), so finiteness of both sides is not needed at that point.
- The left limits of the paths are used only to show that $`\int_0^s e^{X_u}\,du`$ is finite for finite $s$.
- Uniqueness of the Laplace transform at positive arguments (`ext_of_laplace`) is proved from the complex moment-generating function in Mathlib. The outline of that proof follows `Measure.ext_of_mgf_eqOn_Iio` in the [Tau Ceti project](https://github.com/TauCetiProject/TauCeti) (Apache 2.0).

## Not covered

The module does not prove that $I$ has a density, and it does not formalize the examples in the [audit](audit.md) or the literature comparison.
