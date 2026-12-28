# Lean formalization of the continuous Finch problem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3685) with Claude Opus 5.6.

The Lean development covers the theorems of [PROOF.md](PROOF.md) and [JUNCTIONS.md](JUNCTIONS.md): the integral bound, the counterexample to part (iii), the recursive maximum with Finch's formulas, and the description of the integer coincidences. No published theorem is assumed.

Main file: [FinchContinuousMaximum.lean](../../lean/Conjectures/FinchContinuousMaximum.lean). The other modules are [Bound.lean](../../lean/Conjectures/FinchContinuousMaximum/Bound.lean), [Improvement.lean](../../lean/Conjectures/FinchContinuousMaximum/Improvement.lean), [Recursion.lean](../../lean/Conjectures/FinchContinuousMaximum/Recursion.lean), [Contact.lean](../../lean/Conjectures/FinchContinuousMaximum/Contact.lean), [Discrete.lean](../../lean/Conjectures/FinchContinuousMaximum/Discrete.lean) and [Analytic.lean](../../lean/Conjectures/FinchContinuousMaximum/Analytic.lean). All names below are in the namespace `FinchContinuousMaximum`.

## Definitions

Functions are total functions on the real line, and every condition refers only to $`[1,\infty)`$.

* `Feasible f` is Finch's class $`X`$. It asks that $`f`$ be continuous on $`[1,\infty)`$, that $`f(x)\ge x`$ for $`1\le x\lt 2`$, and that $`f(x)\ge(y+1)(x-f(y))`$ for $`x\ge2`$ and $`1\le y\le x`$. Convexity and monotonicity are not required.
* `recipIntegral f` is the integral of $`1/f`$ over $`[1,\infty)`$. It is a Bochner integral, and integrability is proved for every feasible function.
* `IsFinch a` is the recursive maximum: $`a(x)=x`$ on $`[1,2]`$, and for $`x\ge2`$ the value $`a(x)`$ is the greatest element of the set of all $`(y+1)(x-a(y))`$ with $`1\le y\le x`$.
* `finch` is the function built from the recursion interval by interval.
* `discrete` is Finch's integer sequence, with value 1 at 1 and the maximum of $`(j+1)(m-a_j)`$ over $`1\le j\lt m`$ at $`m\ge2`$. The theorem `discrete_isGreatest` states this maximum.
* `next` sends $`(k,v,s)`$ to $`(v+(k+1)s,(k+1)^2s,k+1)`$, and `starts` contains $`(1,1,1)`$, $`(2,2,1)`$ and $`(2,2,2)`$.

## The integral

**Lean excerpt**

```lean
theorem integral_le_four {f : ℝ → ℝ} (hf : Feasible f) :
    MeasureTheory.IntegrableOn (fun x => 1 / f x) (Ici 1) ∧ recipIntegral f ≤ 4

theorem exists_improvement {f : ℝ → ℝ} (hf : Feasible f)
    (h2 : ∀ x ∈ Icc (2 : ℝ) 3, f x = 2 * (x - 1)) :
    ∃ g, Feasible g ∧ recipIntegral f + 1 / 10 ^ 7 < recipIntegral g

theorem finch_not_maximizer :
    ∃ g, Feasible g ∧ recipIntegral finch + 1 / 10 ^ 7 < recipIntegral g
```

The first statement is part (ii). The second is the counterexample to part (iii) for every feasible function with Finch's values on $`[2,3]`$. The theorem `exists_improvement_of_Ico` needs those values only on $`[2,3)`$, so it applies under any reading of the later implicit formulas. The modification is the explicit function `improve f` of Section 2 of the proof.

## The recursive maximum

* `finch_solution`: `finch` solves the recursion, is continuous and feasible, and every solution agrees with it on $`[1,\infty)`$. Uniqueness does not assume continuity.
* `isFinch_iff_Ico`: taking the maximum over $`1\le y\lt x`$, as Finch does on page 4, gives the same recursion.
* `finch_pieces`: the values are $`x`$, $`2(x-1)`$, $`(x+1)^2/4`$, $`3(x-2)`$ and $`(x+4)^2/8`$ on $`[1,2]`$, $`[2,3]`$, $`[3,5]`$, $`[5,8]`$ and $`[8,12]`$.
* `finch_prescription`: for $`3\le x\lt5`$ or $`x\ge8`$ there is exactly one $`y\ge1`$ with $`(y+1)a'(y)+a(y)=x`$, where $`a'`$ is the right derivative, and that $`y`$ gives $`a(x)=(y+1)(x-a(y))`$. This is the implicit prescription on page 1.
* `finch_prescription_deriv`: for $`x\gt8`$ there is exactly one $`y\gt2`$ satisfying the same equation with the ordinary derivative.
* `finch_existsUnique_maximizer`: for $`x\ge2`$ the maximum is attained at exactly one $`y`$.
* `finch_derivative`: the function is convex and strictly increasing, its maximizing argument is continuous, and $`a'(x)=y(x)+1`$ for $`x\gt2`$, with right derivative 2 at 2.
* `contact_subgradient`: at the maximizing $`y`$ the right derivative of $`(y+1)a(y)`$ is at least $`x`$, and for $`y\gt1`$ its left derivative is at most $`x`$.
* `strictConvexOn_mul`: $`(y+1)a(y)`$ is strictly convex on $`[1,\infty)`$.

## The coincidences

**Lean excerpt**

```lean
theorem finch_coincidence {t : ℕ × ℕ × ℕ} (ht : t ∈ starts) (n : ℕ) :
    finch (next^[n] t).1 = (next^[n] t).2.1 ∧ discrete (next^[n] t).1 = (next^[n] t).2.1

theorem finch_infinite_coincidences : {k : ℕ | 1 ≤ k ∧ finch k = discrete k}.Infinite

theorem finch_junctions :
    {x : ℝ | 1 < x ∧ ¬ AnalyticAt ℝ finch x}
      = {2} ∪ {x : ℝ | ∃ t ∈ starts, ∃ n : ℕ, x = (next^[n + 1] t).1}

theorem finch_at_245395 : finch 245395 = 269919540 ∧ discrete 245395 = 269919540
```

The second statement is Finch's conjecture on page 5. The third lists every point above 1 where the function is not real analytic, and `finch_eq_discrete_of_not_analyticAt` says that each of them is an integer where the two functions agree. `coordinate_table` checks the three rows of first coordinates in the written table. `finch_at_six` is the coincidence at 6, where the function is analytic.

## Differences from the written argument

* The loss near 1 is bounded by $`4\epsilon^2`$ instead of the exact $`2\epsilon^2`$. The final gain is still more than $`10^{-7}`$.
* A jump at a junction is expressed by distinct one-sided derivatives of $`a'`$ at the point, not by distinct one-sided limits of $`a''`$. The theorem `IsFinch.hasJump_iterate` proves such a jump at every first coordinate of a successor.

## Not covered

Part (i), the power-function criterion, is Finch's own theorem and is not formalized. The other formulas in his table on page 3 are not checked. The exact supremum, and whether it is attained, remain open in the written result.

The proofs use no `sorry`, `native_decide` or added axiom. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
