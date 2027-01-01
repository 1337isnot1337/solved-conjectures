# Lean formalization of the Coffey–Smith disproof

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#3994](https://github.com/1337isnot1337/solved-conjectures/pull/3994).

The module is `CoffeySmith`. The final statement is `CoffeySmith.coffey_smith_conjecture_false`, and it has no hypotheses. All zeta-function input is proved in the module or taken from Mathlib and the shared package; no published theorem is assumed.

[Lean source](../../lean/Conjectures/CoffeySmith.lean), with [zeta estimates](../../lean/Conjectures/CoffeySmith/Zeta.lean), [zeros near a point](../../lean/Conjectures/CoffeySmith/Local.lean) and [the mean square on circles](../../lean/Conjectures/CoffeySmith/Integral.lean).

## Definitions

- `germ z` is $`\log\bigl(\tfrac{z}{1-z}\zeta(\tfrac1{1-z})\bigr)`$ with `germ 0 = 0`, using Mathlib's `riemannZeta` and the principal logarithm.
- `coeff n` is the real part of the $`n`$th Taylor coefficient of `germ` at $`0`$. The theorem `coeff_eq` shows that the coefficient is real.
- `UpperBound ε` says that there are $`C`$ and $`N`$ with $`\lvert c_n\rvert\le C n^{-1/2+\varepsilon}`$ for all $`n\ge N`$.
- `positiveLarge ε`, `negativeLarge ε` and `largeAbs ε` are the sets of $`n\ge1`$ with $`c_n\gt n^{-1/2-\varepsilon}`$, with $`c_n\lt -n^{-1/2-\varepsilon}`$, and with $`\lvert c_n\rvert\gt n^{-1/2-\varepsilon}`$.
- `count S M` is the number of elements of $`S`$ in $`[1,M]`$, and `HasDensityZero S` says that `count S M / M` tends to $`0`$.
- `RiemannHypothesis` is Mathlib's definition.

A "positive fraction" is read as the weakest requirement, namely that the set does not have density zero. `not_hasDensityZero_of_proportion` shows that a proportion of at least $`\delta\gt 0`$ for all large $`M`$ implies this.

## The named conjecture

**Lean excerpt**

```lean
theorem coffey_smith_conjecture_false :
    ¬ ∀ ε : ℝ, 0 < ε → UpperBound ε ∧ ¬ HasDensityZero (positiveLarge ε) ∧
      ¬ HasDensityZero (negativeLarge ε)
```

The sharper `not_coffey_smith_at` says that the three clauses cannot hold together for any single $`\varepsilon`$ with $`0\lt\varepsilon\lt 1/4`$. `coffey_smith_false_proportion` is the version in which a positive fraction means a positive lower proportion. As a check of the definitions, `coeff_one` shows that $`c_1`$ is Euler's constant.

## Results of the written proof

The constants $`C`$ below may depend on $`\varepsilon`$ where $`\varepsilon`$ appears, and not on $`N`$, $`M`$ or $`h`$.

| Written statement | Lean theorem | Content |
| --- | --- | --- |
| (1) | `dyadic_energy_bound` | Under RH there is $`C`$ such that for all $`N\ge2`$ the sum of $`c_n^2`$ over $`N\le n\le 2N`$ is at most $`CN^{-1/2}\log^3(N+2)`$. |
| (1), stronger | `dyadic_energy_bound_sq` | The same with $`\log^2`$, for all $`N\ge1`$. |
| (2) | `count_bound`, `density_zero`, `density_zero_signed` | Under RH and $`\varepsilon\gt 0`$, the count of `largeAbs ε` up to $`M\ge1`$ is at most $`CM^{1/2+2\varepsilon}\log^2(M+2)`$. If also $`\varepsilon\lt 1/4`$, the set has density zero. |
| (3) | `riemannHypothesis_iff_summable_coeff_sq` | RH holds if and only if the series of $`c_n^2`$ converges. |
| (17), in the series form given by (18) | `translation_modulus` | Under RH, for $`0\lt h\le 1`$ the series of $`c_n^2\lvert e^{inh}-1\rvert^2`$ is at most $`C\sqrt h\,(1+\log(1/h))^2`$. |
| (19) | `summable_weighted` | Under RH and $`\alpha\lt 1/4`$, the series of $`n^{2\alpha}c_n^2`$ converges. |
| (20) | `dyadic_count_bound` | Under RH and $`\varepsilon\gt 0`$, the number of $`n\in[N,2N]`$ in the large set is at most $`CN^{1/2+2\varepsilon}\log^2(N+2)`$. |
| Section 6 | `riemannHypothesis_of_coeff_bound`, `riemannHypothesis_of_upperBound` | A bound $`\lvert c_n\rvert\le Cn^A`$ for all large $`n`$, with $`A`$ a natural number, implies RH. So does `UpperBound ε` for one $`\varepsilon\le 1/2`$. |

## How the proof differs from the written one

For the estimates under RH, the written proof identifies the boundary values of the logarithm with the argument of zeta on the critical line, and uses the Riemann–von Mangoldt formula. The Lean proof stays inside the disk.

- On the circle of radius $`r=1-d`$ with $`11/12\le r\lt 1`$, `meanSquare` bounds the integral of the squared derivative by $`Cd^{-3/2}\log^2(6/d)`$.
- The input about zeta is `local_zeros`: near $`2+it`$ the logarithmic derivative of $`(s-1)\zeta(s)`$ is a sum over nearby zeros up to $`O(\log(\lvert t\rvert+4))`$, and the total weight of those zeros has the same order. It is proved with Jensen's inequality and the Borel–Carathéodory theorem.
- Bessel's inequality for the Taylor coefficients then gives (1).

## Not formalized

The intermediate statements (4)–(16) of the written route are not formalized as stated. These are the boundary sine series, the argument formula on the critical line, the Riemann–von Mangoldt formula and the bounds for $`S(t)`$ and the theta function, the pointwise bounds for the boundary function, the count of mapped zero angles, and the three-region estimate of the translation modulus. The Parseval identity (18) is not formalized either: `translation_modulus` bounds the series on the right of (18), without constructing the boundary function or $`M(h)`$, so (17) itself is not stated for $`M(h)`$. None of the theorems above depends on these statements.
