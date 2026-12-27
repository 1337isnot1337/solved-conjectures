# Lean formalization (partial): lower bounds for common-radius Bohr sets

Source: [`AckelsbergRichterBohr.lean`](../../lean/Conjectures/AckelsbergRichterBohr.lean), namespace `AckelsbergRichterBohr`, proved from Mathlib alone.

This page covers only the negative direction of [PROOF.md](PROOF.md), Section 5: a Bohr set with one common radius has density at least $`(2p+1)^{-s}`$ once the radius is at least $`1/(2p)`$, and the sets $`A_Q`$ force dimension $`s\ge\log(1/(C\alpha))/\log(2p+1)`$. The result is labelled **partial**.

## Definitions

- `distInt x` is $`\|x\|`$, the distance from $`x\in\mathbb R`$ to the nearest integer.
- `cnt S N` counts the elements of $`S\subseteq\mathbb N`$ in $`\{1,\ldots,N\}`$. `HasDensity S d` says $`\mathrm{cnt}(S,N)/N\to d`$. `LowerDensityLE S c` says the lower natural density of $`S`$ is at most $`c`$, that is, for every $`\varepsilon\gt0`$ one has $`\mathrm{cnt}(S,N)\le(c+\varepsilon)N`$ for infinitely many $`N`$.
- `bohr θ ρ` is the centered set $`\{n\ge1:\ \|n\theta_i\|\le\rho\ (1\le i\le s)\}`$ with frequencies `θ : Fin s → ℝ` and one radius $`\rho`$.
- `bohrT t θ ρ` is its integer translate $`\{n\ge1:\ \|(n-t)\theta_i\|\le\rho\ (1\le i\le s)\}`$ with the same $`t\in\mathbb Z`$ in every condition.
- `AQ p Q` is $`A_Q=\{Qm:\ m\ge1,\ m\equiv0\text{ or }1\pmod p\}`$. `ap p Q` is the one-class set $`A'_Q=\{Qm:\ m\ge1,\ m\equiv1\pmod p\}`$, written as the positive integers congruent to $`Q`$ modulo $`pQ`$.

Conditions are non-strict inequalities. The strict variant is not stated in Lean. In particular the page's remark that the obstruction also holds for strict inequalities is not covered by this file.

## Theorems

**Lean excerpt**

```lean
theorem bohrT_lowerDensity_ge {s : ℕ} (t : ℤ) (θ : Fin s → ℝ) {ρ : ℝ} {q : ℕ} (hq : 0 < q)
    (hρ : 1 / (q : ℝ) ≤ ρ) {c : ℝ} (hc : LowerDensityLE (bohrT t θ ρ) c) :
    1 / (q : ℝ) ^ s ≤ c
```

Every integer translate of a rank $`s`$ Bohr set of common radius $`\rho\ge1/q`$ has lower density at least $`q^{-s}`$. With $`q=2p+1`$ this covers every radius $`\rho\ge1/(2p+1)`$, in particular every $`\rho\ge1/(2p)`$.

**Lean excerpt**

```lean
theorem translate_common_radius_log_dimension (C : ℝ) (hC : 1 ≤ C) (p Q : ℕ) (hp4 : 4 < p)
    (hpC : 2 * C < p) (hQ : 0 < Q) :
    HasDensity (AQ p Q) (2 / ((p : ℝ) * Q)) ∧
    HasDensity (AQ p Q + AQ p Q) (3 / ((p : ℝ) * Q)) ∧
    ∀ (s : ℕ) (θ : Fin s → ℝ) (ρ : ℝ) (t : ℤ), AQ p Q ⊆ bohrT t θ ρ →
      LowerDensityLE (bohrT t θ ρ) (C * (2 / ((p : ℝ) * Q))) →
      (p : ℝ) * Q ≤ 2 * C * ((2 * p + 1 : ℕ) : ℝ) ^ s
```

For $`C\ge1`$, an integer $`p\gt\max(2C,4)`$ and $`Q\ge1`$: $`A_Q`$ has natural density $`\alpha=2/(pQ)`$ and $`A_Q+A_Q`$ has natural density $`3/(pQ)`$. If a translate of a common-radius Bohr set of rank $`s`$ contains $`A_Q`$ and has lower density at most $`C\alpha`$, then $`pQ\le 2C(2p+1)^s`$.

**Lean excerpt**

```lean
theorem translate_common_radius_log_dimension_log (C : ℝ) (hC : 1 ≤ C) (p Q : ℕ) (hp4 : 4 < p)
    (hpC : 2 * C < p) (hQ : 0 < Q) (s : ℕ) (θ : Fin s → ℝ) (ρ : ℝ) (t : ℤ)
    (hsub : AQ p Q ⊆ bohrT t θ ρ)
    (hdens : LowerDensityLE (bohrT t θ ρ) (C * (2 / ((p : ℝ) * Q)))) :
    Real.log (1 / (C * (2 / ((p : ℝ) * Q)))) / Real.log ((2 * p + 1 : ℕ) : ℝ) ≤ s
```

This is the stated bound

```math
s\ \ge\ \frac{\log\bigl(1/(C\alpha)\bigr)}{\log(2p+1)},\qquad \alpha=\frac{2}{pQ}.
```

The proof follows the page: if $`\rho\lt1/(2p)`$, differences inside the class $`m\equiv1`$ force $`pQ\theta_i\in\mathbb Z`$, comparing the two classes forces $`Q\theta_i\in\mathbb Z`$, and then the translate contains every multiple of $`Q`$ and has density at least $`1/Q\gt C\alpha`$; otherwise `bohrT_lowerDensity_ge` applies.

**Lean excerpt**

```lean
theorem centered_common_radius_log_dimension (C : ℝ) (hC : 1 ≤ C) (p Q : ℕ) (hp4 : 4 < p)
    (hpC : 2 * C < p) (hQ : 0 < Q) :
    HasDensity (ap p Q) (1 / ((p : ℝ) * Q)) ∧
    HasDensity (ap p Q + ap p Q) (1 / ((p : ℝ) * Q)) ∧
    ∀ (s : ℕ) (θ : Fin s → ℝ) (ρ : ℝ), ap p Q ⊆ bohr θ ρ →
      LowerDensityLE (bohr θ ρ) (C * (1 / ((p : ℝ) * Q))) →
      (p : ℝ) * Q ≤ C * ((2 * p + 1 : ℕ) : ℝ) ^ s
```

The centered statement at doubling one, for the one-class set $`A'_Q`$ whose density and sumset density both equal $`1/(pQ)`$. The theorem `centered_common_radius_log_dimension_log` gives the logarithmic form $`\log(1/(C\alpha))\le s\log(2p+1)`$ with $`\alpha=1/(pQ)`$.

## Scope

Proved: the lower bound on the density of a translated common-radius Bohr set, the densities of $`A_Q`$, $`A_Q+A_Q`$, $`A'_Q`$ and $`A'_Q+A'_Q`$, and the two logarithmic dimension bounds above. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

Not proved: the positive direction of the page (separate widths, the common-radius upper bound $`s\ll_K\log(2/\alpha)`$, Sections 1 to 4 and 6), which needs the Green-Ruzsa theorem, Minkowski's second theorem and the integer Kneser theorem. The threshold statement for $`K\lt3/2`$ (Part 3) is also not formalized. The examples are not claimed to answer the question of Ackelsberg and Richter; they formalize the stated obstructions only. Radii are non-strict and the translate is the same integer in every condition, as on the page.
