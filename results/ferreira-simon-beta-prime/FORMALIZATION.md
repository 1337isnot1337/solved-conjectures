# Lean formalization of the beta-prime convolution identity

The complete theorem of [PROOF.md](PROOF.md), Conjecture 1 of Ferreira and Simon ([arXiv:2108.09244](https://arxiv.org/abs/2108.09244)), is proved in Lean 4 for every $`a>0`$ and $`0\lt b\lt 1/2`$. No step is left as a hypothesis. The final statement is `FerreiraSimonBetaPrime.self_convolution`.

**Lean excerpt**

```lean
noncomputable def gammaRatio (a b : ℝ) : ℝ :=
  Real.Gamma (a+b) / (Real.Gamma a * Real.Gamma b)

noncomputable def beta (a b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal (if 0 < x ∧ x < 1 then gammaRatio a b * x^(a-1) * (1-x)^(b-1) else 0))

noncomputable def betaPrime (a b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal (if 0 < x then gammaRatio a b * x^(a-1) / (1+x)^(a+b) else 0))

theorem self_convolution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb' : b < 1/2) :
    MeasureTheory.Measure.map (fun x : ℝ × ℝ => x.1 + x.2)
      ((betaPrime a b).prod (betaPrime a b)) =
    MeasureTheory.Measure.map (fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + Real.sqrt (x.2.1/x.2.2)))
      ((betaPrime (2*a) b).prod ((beta a (1/2)).prod (beta b (1/2-b))))
```

## What the statement models

`beta a b` and `betaPrime a b` are the measures on the real line with the densities displayed in the written proof. Independence is expressed by product measures. The left side is the law of the sum of two independent variables with law `betaPrime a b`. The right side is the law of

```math
X\left(1+\sqrt{U/V}\right),
```

where $`X`$, $`U`$ and $`V`$ are independent with laws `betaPrime (2*a) b`, `beta a (1/2)` and `beta b (1/2-b)`. The theorem is an equality of measures.

The theorem `laws_isProbabilityMeasure` proves that these four laws are probability measures for every $`a>0`$ and $`0\lt b\lt 1/2`$. The theorems `isProbabilityMeasure_betaPrime` and `isProbabilityMeasure_beta` prove the same for all positive parameters.

## The proof

The Lean proof compares the moments of order $`-t`$ for $`0\lt t\lt 2a`$, which is the interval of the written proof. The way to their equality is different: no hypergeometric function occurs, and the transformation formulas DLMF 15.8.1 and 15.8.15 are neither assumed nor stated. All integrals are taken over the real line in logarithmic coordinates.

- `euler_symm` equates two integrals that are both Euler integrals of one hypergeometric function, with its two numerator parameters exchanged. It is used twice, in `sum_first` and `sum_second`.
- `quadratic` takes the place of the quadratic transformation. It is derived from a Laplace transform for the Macdonald integral (`macdonald`), which comes from writing an exponential as a mixture of Gaussians (`exp_mixture`).
- `transform_eq` collects the constants with the duplication formula and proves that the two sides have equal moments.
- `neg_powers_ext` recovers a law on the positive half-line from its finite moments of order $`-t`$, $`0\lt t\lt r`$. Here $`r=2a`$.

The lemmas `lift_freq`, `weight_int`, `weight_fin`, `local_mgf_ext`, `log_lt_ext` and `powers_ext`, and the definition `weight`, are copied from the accepted Prove2Me solution of `Prove2MeSimonStableInfimum.convex_order` by the author `@soup` (submission b1834127-f32b-445f-a9e6-a8c300a23868, Apache 2.0).

## Scope

The formalization covers the whole parameter range of the conjecture. The explicit $`{}_3F_2`$ formulas for the two Mellin transforms in the written proof are not formalized. Conjectures 2 and 3 of the source are different statements and are not part of this result.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/FerreiraSimonBetaPrime.lean)
