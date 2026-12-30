# Lean formalization of Lyon's conjecture

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3929) with Claude Opus 5.6.

The statement of [PROOF.md](PROOF.md) is formalized in full: the function $`A(a)=2^{1/a}m(a)-a`$ is strictly decreasing on $`(0,\infty)`$, where $`m(a)`$ is the median of the gamma distribution of shape $`a`$ and unit scale. No published theorem is left as a hypothesis. All finite checks are kernel reductions; `native_decide` is not used. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/LyonGammaMedian.lean), with the parts in [lean/Conjectures/LyonGammaMedian](../../lean/Conjectures/LyonGammaMedian).

## Main statements

All names are in the namespace `LyonGammaMedian`.

**Lean excerpt**

```lean
theorem strictAntiOn_lyon :
    StrictAntiOn (fun a => (2:ℝ) ^ (1 / a) * med a - a) (Ioi 0)

theorem lyon_conjecture (m : ℝ → ℝ)
    (hm : ∀ a, 0 < a → 0 < m a ∧
      (∫ t in (0:ℝ)..m a, t ^ (a - 1) * exp (-t)) / Gamma a = 1 / 2) :
    StrictAntiOn (fun a => (2:ℝ) ^ (1 / a) * m a - a) (Ioi 0)

theorem lyon_conjecture_gammaMeasure (m : ℝ → ℝ)
    (hm : ∀ a, 0 < a → ProbabilityTheory.gammaMeasure a 1 (Iic (m a)) = 1 / 2) :
    StrictAntiOn (fun a => (2:ℝ) ^ (1 / a) * m a - a) (Ioi 0)

theorem deriv_A_neg {a : ℝ} (ha : 0 < a) :
    DifferentiableAt ℝ (fun a => (2:ℝ) ^ (1 / a) * med a - a) a ∧
      deriv (fun a => (2:ℝ) ^ (1 / a) * med a - a) a < 0

theorem existsUnique_median {a : ℝ} (ha : 0 < a) :
    ∃! m : ℝ, 0 < m ∧ (∫ t in (0:ℝ)..m, t ^ (a - 1) * exp (-t)) / Gamma a = 1 / 2
```

`med a` is the median chosen by `Classical.choose` for positive `a`. The theorems `lyon_conjecture` and `lyon_conjecture_gammaMeasure` do not mention it: they hold for every function that returns a median at each positive shape.

## The published ingredients

| Statement | Lean name |
|---|---|
| $`0\lt m'(a)\lt 1`$ (Berg and Pedersen) | `median_deriv_bounds` |
| $`m''(a)\gt 0`$ (Berg and Pedersen), and strict convexity of $`m`$ | `median_second_deriv_pos`, `median_strictConvexOn` |
| $`m(a)\gt a-1/3`$ (Chen and Rubin) | `sub_third_lt_med` |
| Stirling expansion through the $`B_{16}`$ term, with remainder between $`0`$ and $`43867/(244188z^{17})`$ for real $`z\gt 0`$ | `stirling_remainder`, strict positivity in `stirling_remainder_pos` |
| The series of DLMF 8.11.4 for $`P(a,x)`$ | `P_series` |

The Lean proofs of the two Berg–Pedersen facts are real-variable arguments that follow their parametrization and integral representation of the median, both of which are proved along the way.

## The written proof, step by step

| PROOF.md | Lean name |
|---|---|
| (1), the four rational constant bounds | `log_two_bounds`, `pi_sq_lt_ten`, `gamma_gt`, `log_three_halves` |
| $`\gamma\gt H_{100}-\log 101`$ | `harmonic_sub_log_lt_gamma` |
| $`\log v=g(a)-\log E(a,m)/a`$ | `log_v` |
| (2), $`g'(a)\le\pi^2/12\lt 5/6`$ | `g'_le`, `g'_lt` |
| $`0\lt q\lt 1`$; the integration by parts formula for $`E`$ | `q_mean`; `E_eq` |
| The partial derivatives $`E_a`$ and $`E_m`$ | `hasDerivAt_E_a`, `hasDerivAt_E_m` |
| (3), and $`e^{-m}\le E\le 1`$ | `Ea_bounds`, `E_ge`, `E_le_one` |
| (4) | `identity_four` |
| The bound on $`\log\Gamma(1+a)`$ | `logGamma_one_add_le` |
| Monotonicity of $`e^{-L/a}a^{-j}`$ for $`j=1,3`$ | `exp_div_pow_mono` |
| $`\log(2P(a,x_0))\gt 449a/6400`$ | `log_two_P_x0` |
| $`v\lt 2/3`$ and (5) | `small_bounds` |
| $`v'\lt 2000/2289`$ on $`(0,1/10]`$ | `small_range` |
| The cubic Taylor inequality, (6), and $`v'\lt 1`$ on $`[7,\infty)`$ | `taylor_exp_neg`, `large_bound`, `large_range` |
| The criterion (7) | `criterion` |
| Nodes, brackets and the $`4256`$ cells | `certificate`, `nodeCheck_sound`, `tripleCheck_sound`, `middle_range` |

Where Lean differs from the written text:

- Inequality (2) is proved from the limit formula for $`\Gamma`$, without the integral representation of $`g'`$ through $`\psi'`$. Accordingly `logGamma_one_add_le` has the constant $`\pi^2/12`$, which is smaller than the $`5/6`$ of the text.
- The intermediate bound on $`v'`$ in the last display of the small range is not stated as a separate lemma; the final bound $`2000/2289`$ is.

## The certificate

The nodes and brackets are those of [medians.json](medians.json), written into the Lean modules `Cert0` to `Cert8`. The theorem `certificate` states that the list has $`4258`$ entries, that their parameters follow the integer recurrence of the text, that every entry passes `nodeCheck` and that every three consecutive entries pass `tripleCheck`. The lemmas `nodeCheck_sound` and `tripleCheck_sound` give the real inequalities:

- `nodeCheck`: the bracket has width at most $`4\cdot 10^{-12}`$ and $`P(a,\ell)\lt 1/2\lt P(a,u)`$;
- `tripleCheck`: inequality (7) holds with a margin of more than $`1125\cdot 10^{-7}`$.

The arithmetic is not the arithmetic of [verify.py](verify.py). Lean uses integers of scale $`2^{80}`$ with its own truncation orders and no enclosure of $`\pi`$ by Machin's formula. So the formalization does not reproduce the verifier's intervals, and it does not state the exact value of the minimum margin printed by the verifier.
