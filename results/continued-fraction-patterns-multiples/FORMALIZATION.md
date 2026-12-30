# Lean formalization of the recurrent pattern theorems

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3886) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the proof.

The development is in the module `Conjectures.ContinuedFractionPatternsMultiples` and its submodules, namespace `ContinuedFractionPatternsMultiples`. Lean takes `EFSTheorem111` as an explicit hypothesis for [the recurrence theorem](PROOF.md) and `ELTheorem18` for [the uniform theorem and its corollary](UNIFORM.md). The notes on [perfect powers](POWERS.md) for exponents $`k\ge2`$ and on [sharpness](SHARPNESS.md) are not formalized.

## Definitions

Partial quotients come from the shared continued fraction module of `Conjectures.QueffelecContinuedFractionNormal`. `partialQuotient x i` is $`\lfloor 1/G^i(\{x\})\rfloor`$ for the Gauss map $`G`$, that is the partial quotient $`a_{i+1}(x)`$ after the integer part. `Occurs x w i` says that the word $`w=(w_0,\ldots,w_{k-1})`$ appears as $`a_{i+1}(x),\ldots,a_{i+k}(x)`$. `convDen β i` is the denominator $`q_i(\beta)`$ of the convergent $`[a_0;a_1,\ldots,a_i]`$, so an occurrence `Occurs β w i` follows $`q_i(\beta)`$ in the sense of the uniform note.

`Bad c x` says $`c\le q\,\lvert qx-a\rvert`$ for all integers $`q\ge1`$ and $`a`$. Badly approximable means `∃ c > 0, Bad c α`, which is $`\inf_{q\ge1}q\|q\alpha\|_{\mathbb Z}>0`$.

The pairs of the proof are modelled with the $`p`$-adic numbers in place of residues modulo every integer: a pair is a real $`2\times2`$ matrix together with a matrix over `ℚ_[p]` for every prime $`p`$. `Pset β` is the set of limits of $`(a_tU(-\beta)L,L)`$ as $`t\to\infty`$ with $`L\in\mathrm{GL}_2(\mathbb Z)`$, and `PU αs Xs n` the set of limits along subsequences in $`i`$ of $`(a_{\log X_i+s}U(-n\alpha_i)L_i,L_i)`$ for a fixed real $`s`$. The structure `Ops` records the three properties of Section 1 that Sections 2 to 6 use, and `Avoid` the excluded open set.

## Cited theorems as hypotheses

`EFSTheorem111` is Theorem 1.11 of Einsiedler, Fishman and Shapira, in the form of the source: for every irrational $`x\in[0,1]`$ and every bound $`B`$ some multiple $`n\ge1`$ has infinitely many partial quotients of $`nx \bmod 1`$ above $`B`$, which is $`\sup_n\limsup_i a_i(nx)=\infty`$.

`ELTheorem18` is Theorem 1.8 of Einsiedler and Lindenstrauss: for every $`\varepsilon>0`$ and integer $`\ell>0`$ there is $`N`$ such that for every real $`\alpha`$ and $`Q>10`$ there are integers $`1\le n\le N`$ and $`1\le q\le Q`$ with $`\|qn^{2\ell}\alpha\|_{\mathbb Z}\le\min(\varepsilon/q,(1+\varepsilon)/Q)`$. The source writes $`n\le N`$ and $`q\le Q`$; we read these as positive integers, since $`n=0`$ would make the inequality trivial and $`q=0`$ would leave $`\varepsilon/q`$ undefined. The distance to the nearest integer is written with an integer $`p`$.

## Main theorems

`recurrent_patterns_of_EFS` is the theorem of the recurrence proof under `EFSTheorem111`. For badly approximable $`\alpha`$, every finite word $`w`$ of positive integers and every $`M\ge1`$, some positive multiple $`n`$ of $`M`$ has $`w`$ occurring at infinitely many indices of the continued fraction of $`n\alpha`$. The word may also be empty, where the claim is trivial. `arbitrarily_large_multipliers_of_EFS` is the form of Bugeaud's Problem 10.55: arbitrarily large $`n`$ have $`w`$ infinitely often in the continued fraction of $`n\alpha`$. The hypothesis on $`\alpha`$ holds for $`\sqrt2`$ with $`c=1/5`$, by `bad_sqrt_two`.

**Lean excerpt**

```lean
theorem recurrent_patterns_of_EFS (hE : EFSTheorem111) {α : ℝ} (hα : ∃ c > 0, Bad c α)
    {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) {M : ℕ} (hM : 0 < M) :
    ∃ n : ℕ, 0 < n ∧ M ∣ n ∧ ∃ᶠ i in atTop, Occurs (n * α) w i
```

`uniform_of_EL` is the theorem of the uniform note under `ELTheorem18`. The proposition `UniformStatement c M w` says that there are integers $`N,L\ge1`$ and a real $`X_0>1`$ such that for every $`\alpha`$ with `Bad c α` and every $`X\ge X_0`$ some positive multiple $`n\le N`$ of $`M`$ has an occurrence of $`w`$ following a denominator $`q_i(n\alpha)`$ in $`[e^{-L}X,e^LX]`$. The proof follows Section 1 of the note on perfect powers with exponent one. The case $`\ell=1`$ of `ELTheorem18` replaces the averaging argument based on Corollary 5.2 of Einsiedler, Fishman and Shapira. The proof then uses the horizontal vector argument of the recurrence proof.

**Lean excerpt**

```lean
theorem uniform_of_EL (hEL : ELTheorem18) {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M) {k : ℕ}
    {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) : UniformStatement c M w
```

For $`c>0`$, `upper_frequency_of_uniform` derives the corollary from `UniformStatement c M w` by counting occurrences in disjoint windows. The proof reuses the multiplier bound $`N`$ from the uniform statement. `upper_frequency_of_EL` applies this argument to `uniform_of_EL`. There are $`N`$ and $`\eta>0`$ depending only on $`c,M,w`$ such that for each $`\alpha`$ with `Bad c α` one fixed positive multiple $`n\le N`$ of $`M`$ has, for infinitely many $`r`$, at least $`\eta r`$ starting indices $`1\le i\le r`$ with $`(a_i(n\alpha),\ldots,a_{i+\lvert w\rvert-1}(n\alpha))=w`$. `limsup_frequency_of_EL` states the bound (3) of the note with the upper limit itself.

**Lean excerpt**

```lean
theorem upper_frequency_of_EL (hEL : ELTheorem18) {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ α : ℝ, Bad c α → ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ M ∣ n ∧
      ∃ᶠ r in atTop, η * r ≤ (#{i ∈ Finset.Icc 1 r | Occurs (n * α) w (i - 1)} : ℝ)
```

## Intermediate statements

- Section 1: `occurs_of_mem_V0` (a basis (2) puts $`w`$ after the convergent of the second height, through the tail lemma `cf_tail`), `Pset_avoid`, `PU_avoid`, `ops_Qα`, `ops_PU` and `avoid_of_Vset`.
- Section 3: `circle_division`, compatible division on the circle avoiding an interval.
- Section 4: `rigid`, an element $`(U(x),C)`$ of the limiting set has $`x`$ integral and every $`C_pU(-x)`$ supported on the axes.
- Section 5: `exists_basis` and `exists_flat` for the recurrence proof, `flat_point` and `exists_flat_PU` for the windows.
- Section 6: `no_identity_limit`, no sequence of pairs with divisible multipliers tends to $`(I_2,C)`$; `flat_contradiction` combines Sections 4 to 6.

## Not covered

- The theorem of the note on perfect powers for exponents $`k\ge2`$, with its division by powers on the circle (which cites Furstenberg, Theorem IV.1), its congruence restriction and its amplification by multiples of the exponent. Only the case $`k=1`$ is formalized, as `uniform_of_EL`.
- The theorem of the sharpness note (a badly approximable number whose multiples all have lower frequency zero of the digit 1001), with its gap lemma for Cantor sets and the tail equivalence of continued fractions under $`\mathrm{GL}_2(\mathbb Z)`$.
- The two cited theorems, which remain hypotheses. Corollary 5.2 of Einsiedler, Fishman and Shapira, used in the uniform note, is not needed by the route formalized here.

## Source

- [Root module](../../lean/Conjectures/ContinuedFractionPatternsMultiples.lean)
- [Recurrence theorem](../../lean/Conjectures/ContinuedFractionPatternsMultiples/Main.lean)
- [Uniform theorem](../../lean/Conjectures/ContinuedFractionPatternsMultiples/UHorizontal.lean)
- [Counting argument for the corollary](../../lean/Conjectures/ContinuedFractionPatternsMultiples/Uniform.lean)
