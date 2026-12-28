# Lean formalization of the counterexample to Rubel’s light open criterion

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3752) with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/RubelLightOpenCriterion.lean) proves the complete theorem of the written proof for every $`n\ge3`$, together with its consequences for harmonic functions. It assumes no unproved theorem. The proof of the second part is different from the written one and does not use triangulations of analytic sets.

## Definitions

Points are elements of `EuclideanSpace ℝ (Fin n)`. The coordinates are numbered from 0 in Lean, so the written $`x_1,x_2,x_3`$ are `x 0`, `x 1`, `x 2`.

* `phi` is the function $`\phi(s)=e^{-1/s^2}\sin\frac1s`$ for $`s\ne0`$ with $`\phi(0)=0`$.
* `rubelMap hn` is the mapping $`U(x)=(x_1^2-x_2^2+\phi(x_3),2x_1x_2,x_3,\dots,x_n)`$, and `rubelFun hn` is its first component $`u`$. The argument `hn` is a proof of `3 ≤ n`.
* `IsLight f` says that every fibre of `f` is totally disconnected.
* Smooth, open and analytic mappings, homeomorphisms and harmonic functions are those of Mathlib (`ContDiff ℝ ∞`, `IsOpenMap`, `AnalyticOnNhd`, `≃ₜ`, `HarmonicOnNhd`).

## Main theorem

The theorem `RubelLightOpenCriterion.rubel_light_open_theorem` contains both parts of the written theorem.

**Lean excerpt**

```lean
theorem rubel_light_open_theorem {n : ℕ} (hn : 3 ≤ n) :
    (ContDiff ℝ ∞ (rubelMap hn) ∧ IsOpenMap (rubelMap hn) ∧ Function.Surjective (rubelMap hn) ∧
      (∀ y, (rubelMap hn ⁻¹' {y}).encard ≤ 2) ∧ IsLight (rubelMap hn) ∧
      ∀ x, rubelMap hn x ⟨0, by omega⟩ = rubelFun hn x) ∧
    ∀ W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ¬ ∃ (W' : Set (EuclideanSpace ℝ (Fin n))) (h : W ≃ₜ W') (v : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen W' ∧ AnalyticOnNhd ℝ v W' ∧ ∀ x : W, rubelFun hn x = v (h x)
```

1. The mapping $`U`$ is $`C^\infty`$, open and onto. Every point has at most two preimages, $`U`$ is light, and its first component is $`u`$.
2. For every neighbourhood $`W`$ of the origin there are no homeomorphism $`h`$ from $`W`$ onto an open set $`W'`$ and real analytic function $`v`$ on $`W'`$ with $`u=v\circ h`$ on $`W`$.

## Consequences for harmonic functions

All of these theorems hold for every $`n\ge3`$.

* `not_harmonic_after_local_homeomorph`: the second part with a harmonic function $`v`$ on $`W'`$.
* `not_harmonic_from_domain`: there is no homeomorphism $`\psi`$ from an open set $`\Omega\subset\mathbb R^n`$ onto $`\mathbb R^n`$ for which $`u\circ\psi`$ is harmonic in $`\Omega`$.
* `not_harmonic_after_homeomorph`: there is no homeomorphism $`\psi`$ of $`\mathbb R^n`$ for which $`u\circ\psi`$ is harmonic.
* `rubel_criterion_not_sufficient`: not every continuous function that is the first component of a continuous light open mapping of $`\mathbb R^n`$ into $`\mathbb R^n`$ is harmonic after a homeomorphism of $`\mathbb R^n`$.

The comment on constant functions is also proved. A constant function is harmonic, but it is not the first component of any open mapping of $`\mathbb R^n`$ into $`\mathbb R^n`$ (`criterion_not_necessary_for_const`).

## The proof of the second part

The written proof compares small loops in the zero set of $`u`$ with the local contractibility of analytic sets, which follows from a theorem of Łojasiewicz. The Lean proof compares critical values.

* **Critical values of analytic functions** (`eventually_eq_of_fderiv_eq_zero`). Let $`v`$ be real analytic at $`q`$. Then $`v(p)=v(q)`$ for all critical points $`p`$ of $`v`$ close to $`q`$. This is proved from the beginning. The [Weierstrass division theorem](../../lean/Conjectures/RubelLightOpenCriterion/Weierstrass.lean) for real analytic functions gives an [induction on the dimension](../../lean/Conjectures/RubelLightOpenCriterion/Critical.lean), which uses derivations on an ultrapower of the real numbers.
* **Topological obstruction** ([`not_analytic_after_homeomorph`](../../lean/Conjectures/RubelLightOpenCriterion/Obstruction.lean)). The function $`\phi`$ has local maxima $`s\gt0`$ with $`\phi(s)\gt0`$ arbitrarily close to $`0`$. Let $`p=(0,0,s,0,\dots,0)`$. Close to $`p`$ the set $`u\gt\phi(s)`$ does not meet the hyperplane $`x_1=0`$, but it has points on both sides in every neighbourhood of $`p`$. Close to a regular point $`q`$ of $`v`$ the set $`v\gt v(q)`$ is connected in arbitrarily small neighbourhoods. So $`h(p)`$ is a critical point of $`v`$ with the value $`\phi(s)\ne0`$. As $`s\to0`$, these points tend to $`h(0)`$, where $`v=0`$. This contradicts the first item.

The consequences also need that harmonic functions are real analytic. The theorem [`analyticAt_of_harmonicAt`](../../lean/Conjectures/RubelLightOpenCriterion/HarmonicAnalytic.lean) proves this in every Euclidean space of dimension at least three, by a representation with the Newtonian kernel.

## Scope

Not formalized are the lemma of the written proof that the curves $`c_k`$ are not null-homotopic in the zero set, which the Lean proof does not need, and the remarks after the proof (the example with Liouville’s theorem and the quasiregular version). As in the written proof, the necessity of the criterion for nonconstant functions is not treated.

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
