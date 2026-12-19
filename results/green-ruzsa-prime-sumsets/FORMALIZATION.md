# Lean formalization of the sumset lower bound

The target is the prediction of Green and Ruzsa that the number of distinct sumsets $`A+A`$ with $`A\subseteq\mathbb Z_p`$ is $`O(p^2 2^{p/3})`$. The module formalizes the main theorem of the [written disproof](PROOF.md), with explicit constants and quantifiers.

In Lean, `GreenRuzsaPrimeSumsets.SS p` is the finset of all sumsets `A + A` with `A : Finset (ZMod p)`, using Mathlib's pointwise addition. So `#(SS p)` is exactly $`\lvert\{A+A:A\subseteq\mathbb Z_p\}\rvert`$. The exponent is `alpha := 7 / 12 * Real.logb 2 (3 / 2)`, and `alpha_gt_third` proves $`\alpha>1/3`$.

## Main theorem

`GreenRuzsaPrimeSumsets.green_ruzsa_sumset_lower_bound` says there are $`c>0`$ and $`N_0`$ such that every prime $`p\ge N_0`$ satisfies

```math
c\,\frac{p^{2+\alpha}}{(\log p)^2}\,2^{p/3}\le\lvert\{A+A:A\subseteq\mathbb Z_p\}\rvert,\qquad \alpha=\frac7{12}\log_2\frac32 .
```

**Lean excerpt**

```lean
theorem green_ruzsa_sumset_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], N0 ≤ p →
      c * (p : ℝ) ^ (2 + alpha) / Real.log p ^ 2 * (2 : ℝ) ^ ((p : ℝ) / 3) ≤ #(SS p)
```

The proof takes $`c=(\log 2)^2/267264`$. The threshold $`N_0`$ comes from an eventual inequality between a polynomial and an exponential in $`\ell=\lfloor\log_2(p/3)\rfloor`$ and is not computed numerically.

`GreenRuzsaPrimeSumsets.green_ruzsa_prediction_false` derives the disproof: no constants $`C`$ and $`N`$ make $`\lvert SS(\mathbb Z_p)\rvert\le C p^2 2^{p/3}`$ hold for all primes $`p\ge N`$. It uses $`\alpha>0`$ and $`\log x=o(x^{\alpha/2})`$.

**Lean excerpt**

```lean
theorem green_ruzsa_prediction_false :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      (#(SS p) : ℝ) ≤ C * (p : ℝ) ^ 2 * (2 : ℝ) ^ ((p : ℝ) / 3)
```

## How the proof follows the written argument

- **Counting construction.** `Bset`, `Aset` and `Dset` encode the set built from a word $`C\in\{0,1\}^m`$ and a shift $`t`$, with $`m=\lfloor p/3\rfloor`$. `mem_D_J` shows that an interval of $`A+A`$ records the word, and `mem_D_H` is identity (1).
- **Union bounds.** The probabilistic union bounds (3) and (4) are proved as exact counts over `Fin m → Bool`. Independence of events with disjoint supports (`two_events`, `multi_events`) and prescribed coordinates (`card_agree`) do the work. `good_card` and `Fam_card` give the size of the resulting family of sumsets.
- **Affine images.** `overlap` is the interval/progression overlap bound (7). `affine_count` counts the affine images $`a+dD`$ of the family inside `SS p`.
- **Parameters and assembly.** `exists_h` and `ellOK_eventually` fix the parameters. `SS_bound_finite` is the resulting explicit finite inequality, valid for each prime $`p`$ with $`\ell`$ large enough. The main theorem follows from it by real analysis.

No theorem on the distribution of primes is used or assumed.

## Coverage

The sumset lower bound and the disproof of the Green–Ruzsa prediction are formalized in full. The axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry` and no custom axiom.

The [difference companion](DIFFERENCES.md) is not formalized. It needs container and removal theorems that Mathlib lacks. The sharp order of $`\lvert SS(\mathbb Z_p)\rvert`$ is open and is not claimed.

[Lean source](../../lean/Conjectures/GreenRuzsaPrimeSumsets.lean)
