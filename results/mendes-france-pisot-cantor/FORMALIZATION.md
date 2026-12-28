# Lean formalization of the Pisot Cantor set counterexample

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3758) with Claude Opus 5.6.

The written result is in [the proof](PROOF.md) with its companion notes [STATE.md](STATE.md), [ANGLES.md](ANGLES.md) and [CYCLES.md](CYCLES.md). It refutes [Bugeaud, Problem 10.61, p. 222](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240). The Lean development is in namespace `MendesFrancePisotCantor`:

* [main module](../../lean/Conjectures/MendesFrancePisotCantor.lean)
* [cubic bases](../../lean/Conjectures/MendesFrancePisotCantor/Cubic.lean)
* [past coefficients](../../lean/Conjectures/MendesFrancePisotCantor/Coeff.lean)
* [uniform distribution transfer](../../lean/Conjectures/MendesFrancePisotCantor/Transfer.lean)
* [reduction to the observable](../../lean/Conjectures/MendesFrancePisotCantor/Reduction.lean)
* [phase factor](../../lean/Conjectures/MendesFrancePisotCantor/Angles.lean)

**Status: partial.** The arithmetic of the cubic family and the deterministic reduction from the observable $`G_n`$ to the powers $`\xi\alpha^n`$ are proved without hypotheses. The existence of a letter sequence that makes $`G_n`$ uniformly distributed modulo one is not formalized. The final theorems take it as an explicit hypothesis. All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

`CubicPisot`, `TwoDigit` and `UniformPowers` agree with the [mission definitions](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/Definitions/Def_Prove2MePisotCantor.lean#L10-L21) up to spacing.

* `CubicPisot α`: $`\alpha>1`$ is integral over $`\mathbb Z`$, its minimal polynomial over $`\mathbb Q`$ has degree 3, and every other complex root of that polynomial has modulus $`\lt 1`$.
* `TwoDigit α x`: $`x=(\alpha-1)\sum_{i\ge0}e_i\alpha^{-(i+1)}`$ with $`e_i\in\{0,1\}`$.
* `UniformPowers α x`: for all $`0\le l\lt u\le1`$ the proportion of $`1\le n\le N`$ with $`\{x\alpha^n\}\in[l,u)`$ tends to $`u-l`$.
* `famA r₀ p` and `famB r₀ H p` are the nearest integers $`a`$ to $`p/r_0`$ and $`b`$ to $`a\sqrt2/H`$, taken with `round` (ties go up; for large primes $`p`$ a tie in $`a`$ is possible only when $`r_0=2/3`$, and $`b`$ never has a tie). `cubicFun a b p` is $`x\mapsto x^3-ax^2+bx-p`$.
* `pastCoeff t r j` is $`wB^j\mathbf e`$ with the matrix, row and column of (1) in STATE.md. `futureCoeff α i` is $`s_i=(\alpha-1)\alpha^{-i}-\mathbf 1_{\{i=1\}}`$. For $`d:\mathbb Z\to\{\pm1/2\}`$ (`IsLetters d`)

```math
G_n=\sum_{i\ge0}(wB^i\mathbf e)\,d_{n-i}+\sum_{i\ge1}s_i\,d_{n+i}
```

is `Gobs α t r d n`. This is $`wZ_n+\sum_i s_id_{n+i}`$ for the bounded state $`Z_n=\sum_iB^i\mathbf e\,d_{n-i}`$. The point $`\xi=(\alpha-1)\sum_{i\ge1}(d_i+1/2)\alpha^{-i}`$ is `xiOf α d`.

* For $`i\ge1`$, `Ttr α t r i` is the [difference of two traces](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/MendesFrancePisotCantor/Angles.lean#L33-L43) $`T_i=\mathop{\mathrm{Tr}}(\alpha^{1-i})-\mathop{\mathrm{Tr}}(\alpha^{-i})`$. Each term has the form $`\mathop{\mathrm{Tr}}(\alpha^{-j})=\alpha^{-j}+v_j/r^j`$ with $`v_j=\beta^j+\overline\beta^j`$. The lemma `traceInv_eq_re` identifies $`v_j/r^j`$ with $`2\,\mathrm{Re}\,\beta^{-j}`$. `Admissible.betaC_root` shows that this $`\beta`$ is a nonreal root of the cubic.

## Theorems proved without hypotheses

**Cubic Pisot bases (the Pisot claims of Section 1 of ANGLES.md).** `family_cubicPisot`: for every rational $`1/2\lt r_0\lt1`$ and every integer $`H\ge2`$ there is $`P_0`$ such that for every $`p\ge P_0`$ the cubic $`X^3-aX^2+bX-p`$ has a real root, and every real root $`\alpha`$ satisfies $`\alpha\gt2`$, $`\alpha\gt p`$ and `CubicPisot α`. This covers a larger range than the written theorem: $`p`$ need not be prime, and $`r_0`$ and $`H`$ need not be close to their limits. The general lemmas `Admissible.cubicPisot`, `Admissible.real_root_unique` and `Admissible.complex_root_norm` also show that the minimal polynomial is the cubic itself, that the real root is unique and lies in $`(\max(p,a-1),a)`$, and that the other two roots have modulus $`\sqrt{p/\alpha}`$. `family_b_lt_p` gives $`b\lt p`$ for $`H\ge3`$ and all large $`p`$. `family_parameters_close` bounds $`\lvert(a-\alpha)-\sqrt2/H\rvert`$ and $`\lvert p/\alpha-r_0\rvert`$ by $`3/(2p)`$. This is (2) in ANGLES.md for $`t`$ and $`r`$, and hence for $`\alpha=a-t`$.

**Traces and the phase factor (Section 2 of ANGLES.md).** `Ttr_eq_div`: if $`p`$ is prime and $`0\lt b\lt p`$, then $`T_i=N_i/p^i`$ with an integer $`N_i`$ prime to $`p`$, for every $`i\ge1`$. `family_one_div_le_dist_kC`: for $`1/2\lt r_0\lt1`$, $`H\ge3`$ and all sufficiently large primes $`p`$, every $`k\ge1`$, every choice of signs $`\delta_i=\pm1`$ and every integer $`m`$,

```math
\left|k\sum_{i=2}^{2+v_p(k)}\delta_iT_{i-1}-m\right|\ge\frac1p .
```

This is the second bound of (4) in ANGLES.md. `family_dist_k_we` is the first bound: the distance from $`k\,w\mathbf e`$ to every integer is at least $`1/(25p^2k^2)`$, for every $`k\ge1`$ and all large $`p`$.

**Past coefficients (identity (4) of STATE.md).** `pastCoeff_eq`, `sum_pastCoeff`, `coeff_int`: $`wB^j\mathbf e=v_j-v_{j+1}`$, the partial sums telescope to $`2-v_n`$, and $`(\alpha-1)\alpha^j-wB^j\mathbf e`$ is the integer $`S_{j+1}-S_j`$, a difference of power sums of the roots. Also $`\lvert v_j\rvert\le2\rho^j`$ with $`\rho=\sqrt r\lt1`$.

**The reduction (Section 1 of STATE.md, deterministic part).** `dist_int_le`: for each $`n\ge0`$ there is an integer $`m_n`$ with

```math
\left|\xi\alpha^n-G_n-m_n\right|\le\frac{\lvert v_n\rvert}2+\frac12\sum_{k\ge0}\lvert wB^{k+n}\mathbf e\rvert ,
```

and the right side tends to zero, as shown in the proof of `uniformPowers_of_ud_G`. `UD.of_tendsto` shows that uniform distribution modulo one is preserved when the difference tends to zero modulo one. `uniformPowers_of_ud_G` combines the two. If `IsLetters d` and $`(G_n)_{n\ge1}`$ is uniformly distributed modulo one, then `TwoDigit α (xiOf α d)` and `UniformPowers α (xiOf α d)`.

## Theorems with the unformalized remainder as a hypothesis

`UniformObservable a p α` says that some two-sided letter sequence makes $`(G_n)_{n\ge1}`$ uniformly distributed modulo one, with $`t=a-\alpha`$ and $`r=p/\alpha`$.

**Lean excerpt**

```lean
theorem family_uniformPowers_of (r₀ : ℚ) (hr₀ : 1 / 2 < r₀) (hr₁ : r₀ < 1) (H : ℕ)
    (hH : 2 ≤ H) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      ∀ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0 →
        2 < α ∧ (p : ℝ) < α ∧ CubicPisot α ∧
          (UniformObservable (famA r₀ p) p α → ∃ ξ : ℝ, TwoDigit α ξ ∧ UniformPowers α ξ)
```

**Lean excerpt**

```lean
theorem unbounded_bases_of
    (hrem : ∃ r₀ : ℚ, 1 / 2 < r₀ ∧ r₀ < 1 ∧ ∃ H : ℕ, 2 ≤ H ∧ ∀ P : ℕ, ∃ p : ℕ, P ≤ p ∧
      ∀ α : ℝ, cubicFun (famA r₀ p) (famB r₀ H p) p α = 0 →
        UniformObservable (famA r₀ p) p α)
    (B : ℝ) : ∃ α x : ℝ, 2 < α ∧ B < α ∧ CubicPisot α ∧ TwoDigit α x ∧ UniformPowers α x
```

The conclusion of `unbounded_bases_of` matches the [mission goal](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/mendes-france-pisot-cantor/goal.lean#L5-L6). Lean assumes that for some admissible $`r_0,H`$ and arbitrarily large $`p`$, a choice of letters makes $`G_n`$ uniformly distributed modulo one. The written argument supplies this step for $`1-r_0`$ sufficiently small, $`H`$ sufficiently large and all sufficiently large primes $`p`$.

## Not covered

* The generic-point argument at the end of Section 1 of STATE.md. It turns a shift-invariant law under which $`G_0`$ is uniform modulo one into a single letter sequence.
* Sections 2 and 3 of STATE.md: the smooth stationary law, the transition probabilities and the derivative bounds (7) and (8).
* The matrix bounds (3), the bound (5) and Section 3 of ANGLES.md. Section 3 uses the Baker–Wüstholz lower bound for linear forms in logarithms, which is not in Mathlib.
* CYCLES.md, the four-path exchange, and the estimates and convex combination of PROOF.md.

## Other work on the problem

**Earlier refutation manuscript.** The three manuscripts [released by ltlittlekk](https://github.com/ltlittlekk/goldbach-book-10-61-evidence/blob/2e2f71b229980e3a561afce926bfb8ff20dd172d/manuscripts/README.md) match the [digests posted on 27 December 2026](https://github.com/ltlittlekk/goldbach-book-10-61-evidence/blob/01baf67f97d6fab96a307727235969e17954a547/EVIDENCE-v1.json) before our draft. Their construction uses quadratic Pisot bases. OpenAI Codex and Cinna Davis developed the cubic family here independently, before those texts were public. We make no priority claim for the disproof. The [source comparison](SOURCES.md) gives the dates and hashes.

[Goldbach verified the separate refutation](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/54162174da76d7c8eb5545c8cae47d3e819a8598) in Lean. That verification concerns the quadratic construction, not the cubic family formalized in part here.
