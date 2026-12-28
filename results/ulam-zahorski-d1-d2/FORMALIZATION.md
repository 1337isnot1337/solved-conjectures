# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3698) with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/UlamZahorskiD1C2.lean) proves the theorem of the [written proof](PROOF.md) in full, together with the answer to Problem 6.5 of Ciesielski and Seoane-Sepúlveda. No published theorem is assumed. Whitney's extension theorem is proved for the case that is needed. All names below are in the namespace `UlamZahorskiD1C2`.

## Definitions

- Functions are functions from $`\mathbb R`$ to $`\mathbb R`$. Perfect sets are Mathlib's `Perfect`: closed sets without isolated points.
- `classD n` is the class $`D^n`$ of $`n`$ times differentiable functions on the line, and `classC n` is the class $`C^n`$ (Mathlib's `ContDiff ℝ n`). `mem_classD_one` and `mem_classD_two` spell out the cases $`n=1`$ and $`n=2`$, and `classC_subset_classD` shows $`C^n\subset D^n`$.
- `UZ F G` says that every $`g\in F`$ agrees with some $`f\in G`$ on an uncountable set.
- `WhitneyCondition K g₀ g₁ g₂` is condition (1) of the written proof on a set $`K`$, uniformly for the pairs of points of $`K`$.
- `Contact g U y` says that $`y`$ is a contact point of $`g`$ in $`U`$, as in Section 3.
- `NowhereConvexConcave g U` says that $`g`$ is neither convex nor concave on any nonempty bounded open interval in $`U`$.

## Theorems

| Lean name | Statement |
| --- | --- |
| `exists_contDiff_eqOn_perfect` | The main theorem. If $`g`$ is differentiable at every point of the nonempty open set $`I`$, there are $`f\in C^2(\mathbb R)`$ and a nonempty perfect set $`Q\subset I`$ with $`f=g`$ on $`Q`$. |
| `uz_D1_C2` | $`\mathrm{UZ}(D^1,C^2)`$ holds. |
| `uz_D1_D2` | $`\mathrm{UZ}(D^1,D^2)`$ holds. This is Problem 6.5. |
| `exists_twice_differentiable_uncountable` | Problem 6.5 without the notation for classes: every differentiable $`g`$ agrees with some twice differentiable $`f`$ on an uncountable set. |
| `whitney_extension` | Section 1. If $`(g_0,g_1,g_2)`$ satisfies Whitney's condition on the compact set $`K\subset\mathbb R`$, there is $`f\in C^2(\mathbb R)`$ with $`f=g_0`$, $`f'=g_1`$ and $`f''=g_2`$ on $`K`$. |
| `exists_whitney_of_convexOn` | Section 2. If $`g`$ is differentiable and convex on a bounded open interval, then $`(g,g',g'')`$ satisfies Whitney's condition on a compact subset of positive measure. |
| `exists_contact`, `exists_contact_pair` | Section 3. Contact points exist, and near each of them there are two contact points with a common tangent line and a slope close to the old one. |
| `exists_whitney_of_nowhere` | Section 4. If $`g`$ is neither convex nor concave on any interval in $`U`$, there are an uncountable compact set $`K\subset U`$ and a function $`c`$ such that $`(g,c,0)`$ satisfies Whitney's condition on $`K`$. |
| `exists_contDiff_eqOn_perfect_second_deriv` | First remark of Section 5. If $`g(x)-\frac L2x^2`$ is neither convex nor concave on any interval in $`I`$, then $`f`$ and $`Q`$ can be chosen with $`f''=L`$ on $`Q`$. |

The main theorem reads as follows.

**Lean excerpt**

```lean
theorem exists_contDiff_eqOn_perfect {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) {g : ℝ → ℝ}
    (hg : ∀ x ∈ I, DifferentiableAt ℝ g x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∃ Q ⊆ I, Perfect Q ∧ Q.Nonempty ∧ EqOn f g Q
```

The function $`g`$ is defined on the whole line in Lean, but its values outside $`I`$ play no role.

## Differences from the written proof

- **Open sets.** The main theorem is proved for every nonempty open set $`I`$. The written theorem is the case of an open interval.
- **Whitney's theorem.** The [Whitney file](../../lean/Conjectures/UlamZahorskiD1C2/Whitney.lean) builds the second derivative first. It is $`g_2`$ on $`K`$ and a cubic polynomial on each gap of $`K`$, chosen so that the values of $`g_0`$ and $`g_1`$ at the ends of the gap fit. Integrating twice gives $`f`$. Continuity of $`g_0,g_1,g_2`$ on $`K`$ is not assumed, since it follows from the condition.
- **Convex case.** The [file for the convex case](../../lean/Conjectures/UlamZahorskiD1C2/Convex.lean) proves a combined form of the Egorov argument. Lusin's theorem is not needed. The condition for $`g'`$ and the continuity of $`g''`$ on the compact set follow from the uniform second-order expansion of $`g`$.
- **Contact points.** The [file for the main case](../../lean/Conjectures/UlamZahorskiD1C2/Cantor.lean) does not use the least concave majorant. For slopes $`m`$ slightly below the old slope it looks at the maximum points of $`g(x)-mx`$ on a short interval. If the maximum point were unique for every such $`m`$, then $`g`$ would be concave on some interval. So for some $`m`$ there are two maximum points, and these are the required contact points.
- **Cantor set.** Each step keeps a bound for all later changes of the slope. This replaces the minimum over initial segments in (2). The constants in the final estimate differ.

## Scope

The other two remarks of Section 5 are comments and are not formalized. Olevskiĭ's counterexample for continuous functions, the failure for $`C^3`$ and the other cases of the generalized Ulam–Zahorski problem are quoted results in the written text. They are not formalized and not used.
