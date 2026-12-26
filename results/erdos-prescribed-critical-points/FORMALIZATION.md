# Lean formalization: prescribed critical points and the radius √3

This formalizes the answer to Erdős's question I.5(a) (1983, p. 491) proved in Sections 1–5 of the [written proof](PROOF.md), in [`ErdosPrescribedCriticalPoints.lean`](../../lean/Conjectures/ErdosPrescribedCriticalPoints.lean) (Lean 4 with Mathlib). The chord estimate is proved at the radius $`\sqrt3`$ used there. The side remarks in §1 on the choice $`C=F(0)`$, including the cited bound of Borwein, Chen and Dilcher, and the large-degree Appendix are not formalized.

## Main statements

All names are in the namespace `ErdosPrescribedCriticalPoints`.

**Lean excerpt**

```lean
def IsAntipodalPair (x : Fin n → ℂ) : Prop :=
  n = 2 ∧ (∀ i, ‖x i‖ = 1) ∧ ∑ i, x i = 0

theorem exists_polynomial_roots_le_sqrt_three (hn : 1 ≤ n) (x : Fin n → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ P : ℂ[X], P.natDegree = n + 1 ∧ P.derivative = ∏ i, (X - C (x i)) ∧
      (∀ z, P.IsRoot z → ‖z‖ ≤ Real.sqrt 3) ∧
      (¬ IsAntipodalPair x → ∀ z, P.IsRoot z → ‖z‖ < Real.sqrt 3)

theorem exists_root_norm_ge_sqrt_three (a : ℂ) (ha : ‖a‖ = 1) (P : ℂ[X])
    (hP : P.natDegree = 3) (h1 : P.derivative.eval a = 0) (h2 : P.derivative.eval (-a) = 0) :
    ∃ z, P.IsRoot z ∧ Real.sqrt 3 ≤ ‖z‖

theorem exists_strict_iff (hn : 1 ≤ n) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) :
    (∃ P : ℂ[X], P.natDegree = n + 1 ∧ (∀ i, P.derivative.eval (x i) = 0) ∧
      ∀ z, P.IsRoot z → ‖z‖ < Real.sqrt 3) ↔ ¬ IsAntipodalPair x

theorem sharp_uniform_radius : IsLeast {R : ℝ | IsUniformRadius R} (Real.sqrt 3)
```

In words:

* For every $`n\ge1`$ and every list of $`n`$ points of the closed unit disk, some polynomial of degree $`n+1`$ has derivative exactly $`\prod_i (X-x_i)`$, so repeated points keep their multiplicity, and all its roots have modulus at most $`\sqrt3`$. If the list is not a pair $`a,-a`$ with $`\lvert a\rvert=1`$, the roots of this polynomial all have modulus less than $`\sqrt3`$.
* For such a pair, every cubic whose derivative vanishes at $`a`$ and $`-a`$ has a root of modulus at least $`\sqrt3`$.
* Hence a polynomial of degree $`n+1`$ with vanishing derivative at the listed points and all roots of modulus less than $`\sqrt3`$ exists exactly when the list is not such a pair.
* `IsUniformRadius R` asks, for every $`n\ge1`$ and every list, for a polynomial of degree $`n+1`$ with all roots of modulus at most $`R`$ whose derivative vanishes at each listed point. The least such real number is $`\sqrt3`$. The definition has the same text as the one used by the [formalization goal](../../integrations/prove2me/missions/erdos-critical-points-sharp-radius/goal.lean), so `sharp_uniform_radius` proves the goal's statement for an identical copy of that definition.

## How the Lean proof follows the written one

| Written proof | Lean |
| --- | --- |
| §1, degrees one and two | `small_degree` |
| §1, sharpness for an antipodal pair | `exists_root_norm_ge_sqrt_three` |
| §2, common point of disks | `exists_common_point` |
| §3, chord estimate (2) and the constant (3) | `chord`, `exists_constant` |
| §4, coincidence theorem for a disk | `substitution_ne_zero`, `coincidence_ne_zero` |
| §4, lower bound (5) | `norm_S_ge` |
| §5, $`M_n\lt B_n`$ | `M_lt_Bn` |
| §5, location of the roots | `roots_lt_of_three_le` |

Some steps are carried out differently.

* No Rouché theorem or root count is used. Write $`G(z)=F(z)-F(z/3)`$ and $`E(z)=F(z/3)-C`$. The quotient of the degree $`n+1`$ reversals of $`E`$ and $`G`$ is holomorphic on a neighbourhood of the closed disk of radius $`1/\sqrt3`$ and has modulus at most $`M_n/B_n\lt1`$ on its boundary. The maximum modulus principle then shows that $`F-C=G+E`$ has no zero with $`\lvert z\rvert\ge\sqrt3`$.
* The reduction of the chord estimate to the vertices writes each pair $`(A_j,B_j)`$ as a nonnegative combination of $`(1+r,1-r)`$ and $`(1-r,1+r)`$ and uses linearity in each pair (`chord_induction`), in place of the monotonicity of a quotient of affine functions.
* The coincidence theorem is proved for a closed disk only, for a linear functional applied to $`\prod_j (1+w_jX)`$. The substitution step is the one in the written proof.

## Checks

The module compiles with warnings as errors, apart from notices about the Lean module system on imports. It has no `sorry`, custom axiom or native computation. `#print axioms` on the four theorems above reports only `propext`, `Classical.choice` and `Quot.sound`.
