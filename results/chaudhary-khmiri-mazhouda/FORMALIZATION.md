# Lean formalization of the Li-coefficient disproof

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof in [#4010](https://github.com/1337isnot1337/solved-conjectures/pull/4010) with Claude Opus 5.6. The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chaudhary-khmiri-mazhouda/PROOF.md) includes a separate [Python certificate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chaudhary-khmiri-mazhouda/verify.py).

The target is the conjecture on printed page 116 of [Chaudhary, Khmiri and Mazhouda, *A note on the behavior of the Li coefficients for automorphic L-functions*](https://files.ele-math.com/articles/jca-28-07.pdf). It says that the real parts of the Li coefficients $`\lambda_\pi(n)`$ are positive and increasing in $`n`$. The Lean proof follows [PROOF.md](PROOF.md) and assumes no unproved theorem. All names below are in the namespace `ChaudharyKhmiriMazhouda`.

## Main statements

`twist_decrease` proves inequality (2) of the written proof. All Li coefficients of the twist exist as complex limits, and

```math
\mathop{\mathrm{Re}}\lambda(2)-\mathop{\mathrm{Re}}\lambda(1)=D\lt-\frac32.
```

**Lean excerpt**

```lean
theorem twist_decrease : ∃ l : ℕ → ℂ, (∀ n, Tendsto (liCutoff xi n) atTop (𝓝 (l n))) ∧
    (l 2).re - (l 1).re = Dvalue ∧ (l 2).re - (l 1).re < -3 / 2
```

`conjecture_false` refutes the conjecture for the unitary Hecke characters of the rationals, which are the representations of $`\mathrm{GL}_1`$ in the source's class.

**Lean excerpt**

```lean
theorem conjecture_false : ¬∀ (ψ : HeckeCharacter) (ξ : ℂ → ℂ), ψ.IsCompletedL ξ →
    ξ 0 ≠ 0 → LiPositiveIncreasing ξ
```

`hecke_monotonicity_false` is the stronger statement in which the conclusion is only that $`\mathop{\mathrm{Re}}\lambda(n)\le\mathop{\mathrm{Re}}\lambda(n+1)`$. `exists_hecke_decrease` states the counterexample directly: some Hecke character has Li coefficients that all exist and satisfy $`\mathop{\mathrm{Re}}\lambda(2)\lt\mathop{\mathrm{Re}}\lambda(1)-3/2`$. `sflat_monotonicity_false` is the same refutation in the analytic class $`\mathcal S^{\sharp\flat}`$ on page 109 of the source.

## What the definitions model

- `liCutoff F n T` is the sum of $`1-(1-1/\rho)^n`$ over the zeros $`\rho`$ of $`F`$ with $`\lvert\mathop{\mathrm{Im}}\rho\rvert\le T`$, each counted with its order of vanishing. A Li coefficient is the limit as $`T\to\infty`$.
- `HeckeCharacter` is the type of continuous homomorphisms from Mathlib's idele class group of the rationals to the unit circle.
- `HeckeCharacter.IsCompletedL` says that an entire function continues the completed L-function of the source from the half-plane $`\mathop{\mathrm{Re}}s>1`$. The conductor, the Euler factors and the archimedean parameter are defined from the local components of the character. The character is a unit-circle character, so a norm twist is allowed. By `HeckeCharacter.IsCompletedL.unique` a character has at most one such function.
- `twistCharacter` is the twist of the quadratic character modulo three by the idele norm to the power $`8i`$. It is built from explicit local characters. The proof checks their product on the nonzero rationals and the continuity on the ideles.
- `LiPositiveIncreasing` and `LiMonotone` quantify over sequences of limits `l n` for $`n\ge1`$. By `exists_li` these limits exist for the twist.
- `SFlatData` lists the axioms (i)–(iv) of $`\mathcal S^{\sharp\flat}`$. The completed function in axiom (iii) is an entire function that equals the displayed product away from the poles of its factors.

## Correspondence with the written proof

| Written proof | Lean |
|---|---|
| Section 1, character and Euler factors | `chi_natCast`, `chi_primitive`, `chi_odd`, `satake_twist`, `hasProd_twist` |
| Section 1, conductor and archimedean parameter | `conductor_twist`, `archimedean_twist`, `xi_isCompletedL` |
| Section 1, analytic axioms | `twist_mem_SFlat` |
| Section 2, symmetries and (3) | `Lam_one_sub`, `conj_Lam`, `Lam_strip`, `shifted_strip`, `xi_functional`, `xi_functional_conj` |
| (4) | `tendsto_sum_first`, `tendsto_sum_second` |
| (5) | `StripFunction.hasSum_re_inv`, `StripFunction.hasSum_re_inv_sq` |
| (6) and (7) | `StripFunction.tendsto_li_one`, `StripFunction.tendsto_li_two`, `logDeriv_eq_Dvalue` |
| (8) and (9) | `emSum_eq`, `norm_Lchi_sub_emSum` |
| (10) and (11) | `norm_Lchi_sub_em_lt`, `cauchy_errors` |
| (12) and (13) | `hasSum_re_digamma`, `hasSum_re_deriv_digamma` |
| (14) and (15) | `re_digamma_bounds`, `re_deriv_digamma_bounds` |
| (16) | `eulerMascheroni_bounds` |
| Table in section 5, gamma terms | `L_table`, `gammaPart_bounds` |
| (19) and the final comparison | `Dvalue_bounds`, `Dvalue_lt` |
| Section 6, vertical shift | `riemann_hypothesis_iff` |

## Differences from the written proof

- Mathlib has no Hadamard product. `PartialFractions.lean` proves the two limits in (4) for entire functions that do not vanish at 0 or at the evaluation point, with $`\log^+\lvert F(z)\rvert=o(\lvert z\rvert^2)`$ by the Borel–Carathéodory inequality. The sums run over the zeros in growing disks.
- The source cites the existence of the Li coefficients. `StripFunction.exists_limit` proves it for the twist by pairing zeros of opposite ordinate about the line $`\mathop{\mathrm{Im}}s=-8`$.
- The interval computation uses complex balls with integer centers and radii over the denominator $`10^{30}`$. The kernel evaluates it with `decide +kernel`. The logarithms and exponentials have their own proved error bounds, so the remainder bounds (17) and (18) of the Python certificate are not used. Bounds for $`\pi`$ come from Mathlib. The stated intervals are the decimal intervals of the written proof.

## Scope

Automorphic representations of $`\mathrm{GL}_N`$ for $`N\ge2`$ are not defined in Lean. The statement for all $`N`$ contains the case $`N=1`$ refuted here. `IsCompletedL` covers the characters whose completed function is entire, so it omits the pure norm twists. That only narrows the class and makes the refutation stronger. Positivity of the real Li coefficients, considered without monotonicity, is not decided.

`riemann_hypothesis_iff` proves that the Riemann hypothesis for the quadratic L-function and for its twist are equivalent. It does not prove either one.

## Source

- [Main statements](../../lean/Conjectures/ChaudharyKhmiriMazhouda.lean)
- [Li sums over zeros](../../lean/Conjectures/ChaudharyKhmiriMazhouda/ZeroSums.lean) and [existence of the limits](../../lean/Conjectures/ChaudharyKhmiriMazhouda/LiExistence.lean)
- [Hecke character](../../lean/Conjectures/ChaudharyKhmiriMazhouda/Hecke.lean) and [its L-function](../../lean/Conjectures/ChaudharyKhmiriMazhouda/HeckeL.lean)
- [Analytic class](../../lean/Conjectures/ChaudharyKhmiriMazhouda/Twist.lean)
- [Ball arithmetic](../../lean/Conjectures/ChaudharyKhmiriMazhouda/Ball.lean) and [interval certificate](../../lean/Conjectures/ChaudharyKhmiriMazhouda/Certificate.lean)
