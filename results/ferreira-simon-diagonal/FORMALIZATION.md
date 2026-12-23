# Lean formalization of Ferreira–Simon's diagonal conjecture

**Status: the full conjecture of Remark 5(b) is proved in Lean, with no
hypothesis left.** The function $`a\mapsto E_{a,a}(-1)`$ is strictly increasing
on $`(0,1)`$. Pollard's formula and both endpoint limits in the
[written proof](PROOF.md) are also proved.

The proof has two modules.

- [FerreiraSimonDiagonal.lean](../../lean/Conjectures/FerreiraSimonDiagonal.lean)
  proves the strict comparison of the integrals and deduces the conjecture from
  the hypothesis `PollardRepresentation`.
- [FerreiraSimonPollard.lean](../../lean/Conjectures/FerreiraSimonPollard.lean)
  proves that hypothesis and draws the conclusions.

## Main statements

The definitions are the real series and Pollard's density.

**Lean excerpt**

```lean
noncomputable def mittagLeffler (a b z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n / Real.Gamma (a * n + b)

noncomputable def density (a r : ℝ) : ℝ :=
  (Real.sin (Real.pi * a) / Real.pi) * r ^ (a - 1) / denominator a (r ^ a)
```

Here `denominator a y` is $`y^2+2\cos(\pi a)y+1`$. The theorems below are in the
namespace `FerreiraSimonPollard`.

**Lean excerpt**

```lean
theorem diagonal_strictMono :
    StrictMonoOn (fun a => mittagLeffler a a (-1)) (Ioo 0 1)

noncomputable def diagonal (a : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ)^n / Real.Gamma (a*n+a)

theorem strict_increase (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    diagonal a < diagonal b

theorem pollard_formula {a x : ℝ} (ha : a ∈ Ioo 0 1) (hx : 0 ≤ x) :
    mittagLeffler a 1 (-(x ^ a)) = ∫ r in Ioi 0, Real.exp (-(x * r)) * density a r

theorem diagonal_tendsto_zero :
    Tendsto (fun a => mittagLeffler a a (-1)) (𝓝[>] 0) (𝓝 0)

theorem diagonal_tendsto_exp_neg_one :
    Tendsto (fun a => mittagLeffler a a (-1)) (𝓝[<] 1) (𝓝 (Real.exp (-1)))
```

- `diagonal_strictMono` is Remark 5(b) for every pair $`0\lt a\lt b\lt 1`$.
- `strict_increase` is the same inequality in the form of the Prove2Me goal, with
  the definition of `diagonal` restated.
- `pollard_formula` gives, for each $`0\lt a\lt 1`$ and every $`x\ge 0`$, the formula

```math
E_a(-x^a)=\int_0^\infty e^{-xr}g_a(r)\,dr .
```

- The last two theorems are the one-sided limits $`0`$ and $`1/e`$ in Section 5 of
  the written proof.

## Proof of Pollard's formula

The written proof cites this classical formula. The Lean proof goes as follows.

1. `integral_density_mul_inv` computes, for $`0\lt a\lt 1`$ and every $`s\gt 0`$,

```math
\int_0^\infty\frac{g_a(r)}{s+r}\,dr=\frac{s^{a-1}}{s^a+1}.
```

Cauchy's theorem is applied on the rectangles $`|\mathop{\mathrm{Re}}z|\le R`$,
$`|\mathop{\mathrm{Im}}z|\le\pi`$ to a quotient with a removable singularity at
$`\log s`$, and $`R`$ tends to infinity.

2. For $`s\gt 1`$, termwise integration gives the same value for the Laplace
   transform at $`s`$ of the function $`x\mapsto E_a(-x^a)`$. By Fubini's theorem it
   is also the Laplace transform of the right side of Pollard's formula.
3. `eq_zero_of_laplace_eq_zero` shows that a continuous function on
   $`(0,\infty)`$ is zero if its Laplace transform converges absolutely and
   vanishes at every $`s\gt 1`$. This gives the formula for $`x\gt 0`$. At
   $`x=0`$ both sides are one.

`diagonal_eq_densityIntegral` then differentiates at $`x=1`$ and gives

```math
E_{a,a}(-1)=\int_0^\infty re^{-r}g_a(r)\,dr .
```

## Checked parts of the comparison

These theorems are in `FerreiraSimonDiagonal`.

- `integral_density_eq_quantile` proves the sine-quantile change of variables
  for the explicit Pollard density.
- `densityIntegral_eq_pairedIntegral` proves the reciprocal pairing.
  `pairedIntegral_strictMono` and `densityIntegral_strictMono` prove strict
  monotonicity on the whole interval.
- `mittagLeffler_at_one_hasDerivAt` derives the diagonal series from the
  derivative of the one-parameter series at one.
- `diagonal_strictMono_of_pollard` deduces Remark 5(b) from
  `PollardRepresentation`. The theorem `pollardRepresentation` now supplies this
  hypothesis.

## Scope and credit

The bound for the crossing points at the end of Section 5 of the written proof is
not formalized. It also uses two results of the source paper, Proposition 1 and
Theorem B.

The uniqueness lemma for moment generating functions near zero is adapted from
the Prove2Me submission `b1834127-f32b-445f-a9e6-a8c300a23868` by @soup, under
[Apache 2.0](../../lean/LICENSE-formalpedia). The other steps use Mathlib and
the earlier module.

The theorems depend only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Replay

From the `lean` directory, with the pinned toolchain on the path:

```sh
lake build Conjectures.FerreiraSimonPollard
```

The scoped check of the earlier module runs from the repository root:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.FerreiraSimonDiagonal \
  --require FerreiraSimonDiagonal.pairedIntegral_strictMono \
  --require FerreiraSimonDiagonal.integral_density_eq_quantile \
  --require FerreiraSimonDiagonal.densityIntegral_eq_pairedIntegral \
  --require FerreiraSimonDiagonal.densityIntegral_strictMono \
  --require FerreiraSimonDiagonal.mittagLeffler_at_one_hasDerivAt \
  --require FerreiraSimonDiagonal.diagonal_strictMono_of_pollard \
  --out results/ferreira-simon-diagonal/verification
```

Its [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ferreira-simon-diagonal/verification/receipt.json)
records the strict build, the audit of all owned declarations and the stock-kernel
replay of `FerreiraSimonDiagonal` only. It does not cover `FerreiraSimonPollard`.
