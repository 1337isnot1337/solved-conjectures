# Lean formalization of the lacunary binary sum results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3887) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the proof.

The module `BugeaudLacunaryIrrationality` proves the elementary direction of the main formula: irrationality, the lower bounds for the irrationality exponent in formula (1) and in Theorem A, and several lemmas used in the four texts. The upper bounds depend on the Schmidt–Schlickewei Subspace Theorem and the repository's height and quotient lemmas. They are not formalized, and the module states no hypothesis for them. The formalization is therefore **partial**.

[Lean source](../../lean/Conjectures/BugeaudLacunaryIrrationality.lean) and its submodules in [the module folder](../../lean/Conjectures/BugeaudLacunaryIrrationality/).

## Definitions

- `GoodApprox x t`: infinitely many pairs `(p, q)` with $`q\gt 0`$, `p` and `q` coprime and $`\lvert x-p/q\rvert\lt q^{-t}`$.
- `irrationalityExponent x`: the supremum in `EReal` of all real `t` with `GoodApprox x t`, so infinite exponents are allowed. `lt_irrationalityExponent_iff` gives the threshold form.
- `IsLacunary n`: `n` is strictly increasing, `0 < n 0`, and $`c\,n_j\le n_{j+1}`$ for some real $`c\gt 1`$ and all large `j`. `isLacunary_iff_liminf` proves this is equivalent to the source hypothesis $`\liminf n_{j+1}/n_j\gt 1`$.
- `binarySum n` is $`\xi=\sum_j 2^{-n_j}`$.
- `window n m H` is $`W(m,H)=\{n_j: m/H\lt n_j\le Hm\}`$. `Choices W S c m H` is Steps 1 and 2: a shift set `S` containing zero with at most `H` elements, each shift in $`[0,m-m/H]`$ and a signed sum of at most `H` window elements, nonzero coefficients of absolute value at most `H`, and the leading-part check. `Component U H l r` says $`[l,r]`$ is a group of Step 3. Pairs are summed, so multiplicities are retained.
- `Beats n m H y` says $`T_H(m)\gt ym`$: the cap $`Hm`$ exceeds $`ym`$, and some choice has every surviving group that starts past `m` start past $`ym`$. This agrees with the reading of the test used by the prove2me mission on `main`. `normalizedScore n H m` is the supremum of the `y` with `Beats n m H y`, which is $`T_H(m)/m`$ for $`m\ge1`$.

## Proved results

`PROOF.md`:

- `main_lower_bound`: for every lacunary `n`, both right-hand sides of formula (1) are at most $`\mu(\xi)`$. This covers the supremum over fixed $`H\ge 8`$, and every choice $`H(m)\ge 8`$ with $`H(m)^3/m\to 0`$. The written equality for varying $`H(m)`$ also requires $`H(m)`$ to tend to infinity. The Lean lower bound does not require this divergence. This is the inequality proved in Section 2. The intermediate statements are `le_irrationalityExponent_of_frequently_beats` and `le_irrationalityExponent_of_frequently_beats_varying`. `main_lower_bound_scales` is the bound for a fixed $`H\ge8`$ along any strictly increasing sequence of scales. `beats_one` and `normalizedScore_mem` check that for $`m\ge1`$ and $`H\ge8`$ the test always holds at $`y=1`$ and the score lies between 1 and `H`. `fixed_window_reverse` is the converse direction of the prove2me goal `fixed_window`.
- `approx_of_choice_eight` is estimate (3). It takes a choice whose surviving late groups start at or after `T`, with $`T\le Hm+1`$, and gives integers with $`0\lt q\le H^2\,2^{m+H^2\lvert W\rvert}`$ and $`\lvert\xi-p/q\rvert\le 8H^2\,2^{-T}`$. The limit statements use `approx_of_choice`, the same estimate with the constant $`16H^2`$.
- `Component.diam_le` (diameter at most `H` times the number of positions) and `window_card_le_linear` (a window has at most $`J+AH`$ elements) give the bound $`L=O(H^3)`$ behind (2). The text's $`O(H^2(1+\log H))`$ is sharper and is not proved here.
- `binarySum_irrational` proves irrationality using arbitrarily large gaps. `two_le_irrationalityExponent` applies Mathlib’s Dirichlet approximation theorem to obtain $`\mu(\xi)\ge 2`$.

`EXAMPLES.md`:

- `max_two_limsup_le_irrationalityExponent`: $`\max(2,\limsup n_{j+1}/n_j)\le\mu(\xi)`$ for every lacunary sequence. This is the lower bound in (2) of Theorem A, proved by truncation.
- `hankel_order_le` is the coefficient estimate implying (6), over any field. Suppose the Hankel determinant of size `b` is nonzero, $`m\lt b`$, $`Q\ne 0`$ and both `P` and `Q` have degree at most `m`. Then $`QF-P`$ has a nonzero coefficient in some degree `d` with $`m\lt d\le m+b`$.
- `reflectList_gap` proves the gap bound (8) of Section 2 for rule (7). Start with zero. For $`0\lt p_1\lt\cdots\lt p_r`$ with $`r\ge1`$, at each step append $`p_i-a`$ for every listed $`a\lt p_i/2`$. The final maximum is $`p_r`$. The gaps are bounded by the maximum of $`p_1`$ and the values $`p_{i+1}-2p_i`$ for $`1\le i\lt r`$. `reflectStep_gap` starts with any finite set containing zero with maximum $`b`$ and gaps at most $`G`$. Reflecting at $`p\gt b`$ by the same rule gives maximum $`p`$ and gaps at most $`\max(G,p-2b)`$. The algebraic fact that the adjoined indices are normal is not formalized.
- `irrationalityExponent_add_rat`: adding a rational to an irrational number does not change its exponent. Section 4 uses this when it changes a finite part of the sum.

`BOUND.md`:

- `theoremC_lower` is the lower inequality in (1) of Theorem C, for every $`H\ge8`$ and every cap.
- `leading_partial_sum_ge` is the leading-term estimate of Section 3. Take signed powers $`\pm 2^{-s_i}`$ with nondecreasing nonnegative integer exponents and $`s_0=0`$. If every partial sum of length $`1\le k\le K`$ is nonzero, then for each such $`k`$ its absolute value is at least $`2^{1-k}`$.

`RECURRENCE.md`:

- `theoremD_irrational` is the irrationality assertion of Theorem D. Fix an integer base $`b\ge 2`$, lacunary positions and nonzero eventually periodic rational coefficients $`d_j`$. Then $`\sum_j d_j b^{-n_j}`$ is irrational. The recurrence hypothesis is not needed for this assertion, so the Lean statement omits it. `irrational_of_bounded_coef` is the case of bounded nonzero integer coefficients.
- `irrationalityExponent_add_rat` is the shift invariance used in Section 1.
- `ht_add_le` is the height inequality $`\mathop{\mathrm{ht}}(u+v)\le 2\mathop{\mathrm{ht}}(u)\mathop{\mathrm{ht}}(v)`$ of Section 3, where `ht` is the maximum of the absolute numerator and the denominator in lowest terms.

**Lean excerpt**

```lean
theorem main_lower_bound {n : ℕ → ℕ} (hn : IsLacunary n) :
    max 2 (⨆ (H : ℕ) (_ : 8 ≤ H), Filter.limsup (fun m => normalizedScore n H m) atTop)
        ≤ irrationalityExponent (binarySum n) ∧
      ∀ Hf : ℕ → ℕ, (∀ m, 8 ≤ Hf m) →
        Tendsto (fun m : ℕ => (Hf m : ℝ) ^ 3 / m) atTop (𝓝 0) →
        max 2 (Filter.limsup (fun m => normalizedScore n (Hf m) m) atTop)
          ≤ irrationalityExponent (binarySum n)
```

## Not covered

- `PROOF.md`: the reverse inequality in (1), that is Sections 3–5 with the height calculation (4)–(7), the short quotient (8)–(9) and the passage from approximations to gaps (10)–(11). Also not covered: the equality for scales with ratios tending to one and the bit-complexity remarks.
- `EXAMPLES.md`: the upper bound in Theorem A and its example $`\lfloor\sqrt j\,\rho^j\rfloor`$; Theorem B; (4), (5) and (7) as algebraic statements; and the block estimates (9)–(12).
- `BOUND.md`: the upper inequality of Theorem C, Sections 1, 2, 4 and 5, including the decidability application, and all of Section 3 except the leading-term estimate above. The missing parts of Section 3 are the replacement of large coefficients by determinants, the bounds on the number and length of the shifts, and the verification of Step 2.
- `RECURRENCE.md`: that $`\mu`$ is a finite real algebraic number, its computability, the exact-value procedure, the Corollary on morphic numbers, and (1)–(13).

The upper bounds and the algebraicity results use the Subspace Theorem, Skolem–Mahler–Lech and quantifier elimination, together with the repository's own lemmas built on them. The other parts listed, such as the normal-index algebra and the construction in Theorem B, are elementary but have not been formalized. None is assumed as a hypothesis, since no proved statement here derives from them.

## Checks

Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no custom axiom.
