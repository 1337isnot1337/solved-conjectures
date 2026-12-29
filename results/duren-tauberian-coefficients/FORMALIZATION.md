# Lean formalization of the coefficient estimate and its sharpness

The written proof is by Claude and Cinna Davis. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3787) with Claude Opus 5.6.

Both theorems of the [written proof](PROOF.md) are proved in Lean without extra hypotheses: `DurenTauberianCoefficients.theorem1` and `DurenTauberianCoefficients.theorem2`. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- `coef f n` is the Taylor coefficient $`f^{(n)}(0)/n!`$, defined by Mathlib's `iteratedDeriv`. It is the $`a_n`$ of the written proof.
- `IsS f` is the class $`S`$: `f` is complex differentiable and injective on the open unit disc, $`f(0)=0`$ and $`f'(0)=1`$. Values outside the disc play no role.
- `RadialRate f lam δ` is the hypothesis on the radius, with Mathlib's `IsBigO` along $`r\to1-`$:

```math
(1-r)^2f(r)=\lambda+O\bigl((1-r)^\delta\bigr).
```

## Theorems

`theorem1` states that for every $`f\in S`$, every complex $`\lambda\ne0`$ and every real $`\delta\gt0`$ that satisfy this hypothesis

```math
\frac{a_n}{n}-\lambda=O\bigl(n^{-\min(\delta,1)/2}\bigr)\qquad(n\to\infty).
```

The implied constant may depend on $`f`$, $`\lambda`$ and $`\delta`$.

`theorem2` states that for every real $`\delta\gt0`$ there are $`f\in S`$ and $`\lambda\ne0`$ that satisfy the hypothesis, while $`a_n/n-\lambda`$ is not

```math
O\bigl(n^{-\min(\delta,1)/2}(\log n)^{-3}\bigr).
```
`exponent_best_possible` deduces that for every $`\delta\gt0`$ one function in $`S`$ shows that no exponent above $`\min(\delta,1)/2`$ is possible. For the Koebe function, `radialRate_koebe` proves the radial bound with $`\lambda=1`$ for every real $`\delta\le1`$. Together with `isS_koebe` this gives the hypotheses of `theorem1` for $`0\lt\delta\le1`$.

**Lean excerpt**

```lean
theorem theorem1 {f : ℂ → ℂ} {lam : ℂ} {δ : ℝ} (hf : IsS f) (hl : lam ≠ 0) (hδ : 0 < δ)
    (h : RadialRate f lam δ) :
    (fun n : ℕ => coef f n / n - lam) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(min δ 1 / 2))

theorem theorem2 {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : ℂ → ℂ) (lam : ℂ), IsS f ∧ lam ≠ 0 ∧ RadialRate f lam δ ∧
      ¬ (fun n : ℕ => coef f n / n - lam) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(min δ 1 / 2)) * Real.log n ^ (-3 : ℤ)
```

## The cited facts

The written proof cites three known facts. The Lean proof does not assume them.

- **Growth theorem.** The proof uses the bound $`|F'(\zeta)|\le2(1-|\zeta|)^{-3}`$, which follows from de Branges' theorem $`|a_n|\le n`$, and $`|F(-\tfrac12)|\ge\tfrac29`$, which is derived from Koebe's quarter theorem and a slit map.
- **Bazilevich's theorem.** It is proved with a larger constant, $`\sum n|c_n|^2\le\log(1/\alpha)`$ in place of $`\tfrac12\log(1/\alpha)`$. The larger constant is enough for `theorem1`. The proof sums Milin's inequalities in the sense of Abel.
- **First Lebedev–Milin inequality.** It is proved directly.

The [Grinshpan development](../../lean/Conjectures/GrinshpanUnconditional.lean) proves Milin's inequalities for terminal maps of Löwner chains and approximates every function in $`S`$ coefficientwise by such maps. The module `Conjectures.DurenTauberianCoefficients.Milin` passes the inequalities to the limit, identifies the Taylor coefficients of $`\log(f(z)/z)`$ and derives de Branges' bound $`\lvert a_n\rvert\le n`$ from Robertson's inequality.

## Differences from the written proof

- In `theorem1` the dyadic pieces of the ring are given by $`2^{-j}\lt|1-z|\le2^{1-j}`$, and both terms on a piece are estimated after the substitution $`\zeta=(z-\rho)/(1-\rho z)`$.
- In `theorem2` the scales are $`Y_l=\exp(4\cdot2^l)`$ for $`l\ge0`$, so that again $`Y_{l+1}=Y_l^2`$. The rest of the construction is that of Sections 4 and 5.

## Not covered

The remarks in Section 6 of the written proof are not formalized. The sharp constant in Bazilevich's theorem is not proved. The exact order of the best error term between the two bounds is open in the written proof and here.

## Source

The final statements are in the [Lean source](../../lean/Conjectures/DurenTauberianCoefficients.lean), and the proofs are in the [submodules](../../lean/Conjectures/DurenTauberianCoefficients).
