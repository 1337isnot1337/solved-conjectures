# Lean formalization of the Johansen–Helleseth–Kholosha sums (partial)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3925) with Claude Sonnet 5.6. OpenAI Codex wrote the proofs for Cinna Davis’s project.

Source: [`JohansenHellesethKholosha.lean`](../../lean/Conjectures/JohansenHellesethKholosha.lean), namespace `JohansenHellesethKholosha`. Written proofs: [Gold sum](PROOF.md), [companion identity](COMPANION.md), [cross-correlation](CORRELATION.md), [factorization](FACTORS.md), [blocks](BLOCKS.md), [flags](FLAGS.md).

**Status: partial.** The reductions are kernel-checked. The core algebro-geometric step of the written proofs is not formalized and enters as two explicit hypotheses, which are statements of this repository's own written theorems, not published results. The conditional theorems are therefore not unconditional proofs of the conjectures.

## What is checked

* `goldSum n k` is $`\sum_{x\in\mathbb F_{2^n}^\times}(-1)^{\mathop{\mathrm{Tr}}(x^{2^k+1}+x^{-1})}`$ over `GaloisField 2 n` with the absolute trace to `ZMod 2`.
* `GeneratorIndependence` (a `Prop`) is the trace-pair part of the Theorem of [PROOF.md](PROOF.md): for every finite extension $`L/E`$ in characteristic two and any two generators $`\sigma,\sigma'`$ of $`\mathrm{Gal}(L/E)`$, the joint distribution of $`(\mathrm{Tr}_{L/E}(x\sigma(x)),\mathrm{Tr}_{L/E}(1/x))`$ over $`x\in L^\times`$ is the same. It quantifies over `E L : Type` (universe 0), which is all the reduction needs.
* `goldSum_eq_goldSum_gcd_of_generatorIndependence` proves $`G_n(k)=G_n(\gcd(n,k))`$ for all $`n\ge1`$, $`k`$, from `GeneratorIndependence`. This formalizes the deduction in PROOF.md: the subfield $`E`$ with $`q=2^d`$, the fact that both $`x\mapsto x^{2^k}`$ and $`x\mapsto x^{2^d}`$ generate $`\mathrm{Gal}(L/E)`$, and transitivity of the trace.
* `goldSum_eq_goldSum_gcd_of_quotient_mem` and `goldSum_eq_goldSum_gcd_of_n_mem` prove the identity unconditionally when $`n/\gcd(n,k)\in\{1,2,3,4,6\}`$, in particular for all $`k`$ when $`n\in\{1,2,3,4,6\}`$.
* `generatorIndependence_of_finrank_mem` proves `GeneratorIndependence` unconditionally for extensions of degree $`1,2,3,4,6`$.
* `companionSum_one` proves, for every finite field of characteristic two, the evaluation of Section 4 of [COMPANION.md](COMPANION.md): with $`f_1(1)=0`$ and $`f_1(v)=v^2(v^2+1)/(v^2+v)^3`$ elsewhere, $`\sum_{v\ne0}\psi(f_1(v))=\sum_{x\ne0}\psi(x+1/x)`$. It uses the Artin–Schreier map $`v\mapsto v^2+v`$ (two-to-one onto the trace-zero elements) and $`\sum_x\psi(x)=0`$.
* `CompanionIndependence` (a `Prop`) is the claim of Sections 1–3 of COMPANION.md that $`\sum_{v\ne0}\psi(f_k(v))`$ over $`\mathbb F_{2^n}`$ is independent of $`k`$ when $`\gcd(n,k)=1`$. `companionSum_eq_kloosterman` derives the companion identity from it.

**Lean excerpt**

```lean
theorem goldSum_eq_goldSum_gcd_of_generatorIndependence (hGI : GeneratorIndependence)
    {n : ℕ} (hn : n ≠ 0) (k : ℕ) : goldSum n k = goldSum n (Nat.gcd n k)

theorem companionSum_one : companionSum F 1 = kloosterman F
```

## What is not covered

* The norm refinement $`N_{L/E}(x)`$ of the rotation theorem.
* The proof of `GeneratorIndependence` (spectral curve, fractional ideals, Picard group, Lang's theorem; PROOF.md Sections 1–5) and of `CompanionIndependence` (period matrices and projective lifts; COMPANION.md Sections 1–3).
* The moment computation and frequencies of [CORRELATION.md](CORRELATION.md), which also cites a published four-variable count.
* The L-polynomial factorization of [FACTORS.md](FACTORS.md), [BLOCKS.md](BLOCKS.md) and [FLAGS.md](FLAGS.md), and the cycle-polynomial and matching-polynomial identity of PROOF.md Section 1.

## Checks

The file compiles with `-DwarningAsError=true`. `#print axioms` on the four main theorems above shows only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` and there are no custom axioms.
