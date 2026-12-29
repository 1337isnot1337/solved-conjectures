# Lean formalization

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3852) contributed the Lean formalization with Claude Opus 5.6. Claude found and wrote the proof for Cinna Davis’s project.

The theorem of the [written proof](PROOF.md) is formalized without assumptions beyond its hypotheses, and so are its two lemmas, statement (8) and the results in the remarks listed below. The answer to the question of Gnuschke and Pommerenke is `HadamardGapLowerGrowth.exceptional_set_null`. The main file is [HadamardGapLowerGrowth.lean](../../lean/Conjectures/HadamardGapLowerGrowth.lean). No published theorem is assumed.

## Statements

Throughout, $`q\gt1`$, the exponents are natural numbers $`n_0\ge1`$, $`n_{k+1}\ge q\,n_k`$, the series $`f(z)=\sum_{k\ge0}a_kz^{n_k}`$ converges in the open unit disc, and $`m_0(r)=\max_k|a_k|r^{n_k}`$. Coefficients may be 0.

**The theorem**, `liminf_eq_zero`. If $`m_0(r)\to\infty`$ as $`r\to1^-`$, then for almost every real $`\theta`$

```math
\liminf_{r\to1^-}\frac{|f(re^{i\theta})|}{m_0(r)}=0 .
```

**Lean excerpt**

```lean
theorem liminf_eq_zero (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) : ∀ᵐ θ : ℝ, lowerLimit f a n θ = 0

theorem ae_frequently_lt (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) :
    ∀ᵐ θ : ℝ, ∀ ε > 0, ∃ᶠ r : ℝ in 𝓝[<] 1, ‖f (r * cexp (θ * I))‖ < ε * maxTerm a n r

theorem exceptional_set_null (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) :
    volume {θ ∈ Set.Ico 0 (2 * π) | 0 < lowerLimit f a n θ} = 0
```

* `ae_frequently_lt` is the same theorem without lower limits: for almost every $`\theta`$ and every $`\varepsilon\gt0`$ there are $`r\lt1`$ arbitrarily close to 1 with $`|f(re^{i\theta})|\lt\varepsilon m_0(r)`$.
* `exceptional_set_null` says that the set of Problem 5.67, on which the lower limit is positive, has measure 0.

**The remarks.** The first, second and fifth statements below assume $`q\gt1`$ and $`m_0(r)\to\infty`$.

* `liminf_eq_zero_const_add`: the theorem holds for $`w+f(z)`$ with any constant term $`w`$. The largest term is then $`\max(|w|,m_0(r))`$.
* `exists_maxTerm`: for $`0\lt r\lt1`$ the maximum in $`m_0(r)`$ is attained.
* `tendsto_maxTerm_iff`: $`m_0(r)\to\infty`$ exactly if the coefficients $`a_k`$ are unbounded.
* `Example.tendsto_ratio`: for $`f(z)=\sum_{k\ge1}kz^{2^k}`$ the ratio $`|f(r)|/m_0(r)`$ tends to infinity as $`r\to1^-`$. `Example.isGapSeries` and `Example.tendsto_maxTerm` show that this series satisfies the hypotheses of the theorem with $`q=2`$, and `Example.lowerLimit_zero` says that its lower limit at $`\theta=0`$ is $`\infty`$.
* `doubling_iff`: let $`\nu(r)`$ be the last index of a term of largest modulus. Then $`m_0(\frac12(1+r))/m_0(r)`$ is bounded for $`r`$ near 1 exactly if $`n_{\nu(r)}\log\frac1r`$ is bounded for $`r`$ near 1. This is the condition under which Gnuschke and Pommerenke had proved the theorem, in the two forms of the second remark. `lastMax_spec` proves the defining property of $`\nu(r)`$, and `lastMax_mono` says that $`\nu(r)`$ does not decrease, which is the second statement of (1).

**The lemmas.** `lemma_one` and `lemma_two` are Lemmas 1 and 2. In Lemma 1 the frequencies are real numbers and the constant depends only on $`q`$. In Lemma 2 the constant is 11. The statement (8) is `ae_not_tendsto`: for almost every $`\theta`$ the ratio does not tend to infinity.

## Definitions

* `IsGapSeries q n a f` is the structure of the module [HadamardGapDeficiency.lean](../../lean/Conjectures/HadamardGapDeficiency.lean). It says that $`n_0\ge1`$, that the exponents have ratio at least $`q`$, and that the series converges to `f z` at every point of the open unit disc. The values of `f` outside the disc play no role.
* `maxTerm a n r` is the supremum of $`|a_k|r^{n_k}`$ over all $`k`$.
* `lowerLimit f a n θ` is the lower limit of $`|f(re^{i\theta})|/m_0(r)`$ as $`r\to1`$ from below, as an element of $`[0,\infty]`$. So the value $`\infty`$ is not confused with 0.
* `lastMax a n r` is $`\nu(r)`$.
* `Core q n a` states the hypotheses in the coordinate $`x=-\log r`$, with real exponents. `c`, `mu`, `F` and `Z` are the functions $`c_k(x)`$, $`\mu(x)`$, $`f(x,\theta)`$ and $`Z(x,\theta)`$ of Section 1.

## The proof in Lean

The development follows the written proof, with these changes.

* The supermartingale of Section 2 is replaced by a finite induction on the levels, which bounds the measure of the set on which the ratio stays large. At every step the sum $`\sum_kc_k(x)^2`$ grows by at least $`\mu(x)^2`$, so a given level is passed after finitely many steps.
* The index $`\kappa(x)`$ is defined with the constant $`2q/(q-1)`$ in place of $`\sigma_1`$, and with some largest term in place of the last one.
* The limits in Section 3 are taken along a nonprincipal ultrafilter in place of subsequences.
* The maximum principle for $`e^{i\lambda w}/F(w)`$ replaces the minimum principle for superharmonic functions. The convexity of $`\log M`$ is not needed.
* The coefficients are found from mean values of $`F_m(u)-F_m(u+i)`$ over long intervals in place of a Schwartz function.
* The cases $`\lambda=0`$ and $`\lambda\gt0`$ end in the same lemma, and the last contradiction is a statement about one interval with explicit errors.

| File | Content |
| --- | --- |
| [Moments](../../lean/Conjectures/HadamardGapLowerGrowth/Moments.lean) | The sums (2), moments of lacunary sums, Lemma 1 |
| [LogStep](../../lean/Conjectures/HadamardGapLowerGrowth/LogStep.lean) | Lemma 2 and the mean value inequality for one step |
| [Levels](../../lean/Conjectures/HadamardGapLowerGrowth/Levels.lean) | The largest term, the first inequality of (1), (3), (4) and the next level |
| [Finite](../../lean/Conjectures/HadamardGapLowerGrowth/Finite.lean) | The induction on the levels and (8) |
| [Variance](../../lean/Conjectures/HadamardGapLowerGrowth/Variance.lean) | The contradiction at the end of Section 3 |
| [Rescale](../../lean/Conjectures/HadamardGapLowerGrowth/Rescale.lean) | The rescaled series and estimates that are uniform in $`m`$ |
| [Limit](../../lean/Conjectures/HadamardGapLowerGrowth/Limit.lean) | The limit (12) and the coefficients |
| [Final](../../lean/Conjectures/HadamardGapLowerGrowth/Final.lean) | The two cases of Section 3 |
| [Density](../../lean/Conjectures/HadamardGapLowerGrowth/Density.lean) | Density points and the choice of the levels |

## Not covered

The comments in Section 4 on the scale on which $`f`$ changes are not formalized. The earlier theorem of Gnuschke and Pommerenke is a special case and has no separate statement.
