# Lean formalization of the lower bounds and the exponent range

This is a partial formalization of the [rainbow four-cycle notes](README.md). It proves, without hypotheses, the range of the invariants $`\sigma`$ and $`\beta`$, the characterization of the exponent $`7/4`$, and the three deterministic lower bounds on $`R(L)`$ for squares with few intercalates (the block construction, $`R(L)\ge n^{\beta-\eta}`$ and $`R(L)\ge n^2P_n/8`$). It passes to the uniform random square through one explicit hypothesis, the intercalate count of Kwan, Sah and Sawhney. None of the upper bounds for random squares is formalized.

[Lean source](../../lean/Conjectures/Erdos810TypicalLatin.lean), with the modules in [the Erdos810TypicalLatin folder](../../lean/Conjectures/Erdos810TypicalLatin/). All declarations are in the namespace `Erdos810TypicalLatin`. The build uses no `sorry` and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

A Latin square of order $`n`$ is an array `Fin n → Fin n → Fin n` with no symbol repeated in a row or a column. This reuses `LatinSquareSymbolCoverage.IsLatin` and the finite set `latinSquares n` of all such arrays. The uniform random Latin square is the uniform distribution on that set: `prob n P` is the number of Latin squares satisfying `P` divided by the number of all Latin squares.

A rectangle is a pair of rows $`i\lt i'`$ and a pair of columns $`j\lt j'`$. It is bad (`IsBad`) if a diagonal repeats a symbol and an intercalate (`IsIntercalate`) if both do. `B L S` counts the bad rectangles with all four cells in the set of cells `S`. `R L` is the largest size of a set of cells in which every fully selected rectangle has four different symbols, and `I L` is the number of intercalates.

For a template `F : Set (X × Y × Z)` on finite types, `q F` and `h F` are the averages

```math
q(F)=\mathbb E\,F(x,y,z),\qquad h(F)=\mathbb E\,F(x,y,z)F(u,v,z)F(x,v,w)F(u,y,t)
```

over independent uniform variables. `sigma` is the supremum of $`\log h(F)/\log q(F)`$ over all templates with $`0\lt q(F)\lt 1`$ on arbitrary finite types, and `beta` is $`2-1/(\sigma-1)`$. `Pn n` is the largest $`q(F)`$ over $`F\subseteq[n]^3`$ with $`n\,h(F)\le 24\,q(F)`$; this is the optimization of the [finite optimization note](LATIN-PROFILE.md).

## Proved statements

- `rainbow_iff_B_eq_zero`: in a Latin square, a selection has only four-symbol rectangles exactly when `B L S = 0`. `card_sub_B_le_R`: $`|S|-B(S)\le R(L)`$.
- `q_pow_six_le_h`: $`h(F)\ge q(F)^6`$ for every template.
- `sigma_mem` and `beta_mem`: $`5\le\sigma\le 6`$ and $`7/4\le\beta\le 9/5`$. The lower bound on $`\sigma`$ uses the exact counts `q_cyc`, `h_cyc` and `hI_cyc` of the progression-free template in a finite abelian group and Behrend's sets from Mathlib (`exists_apFree_zmod`).
- `rpow_sigma_le_h` and `sigma_le_of_forall`: $`\sigma`$ is the least exponent with $`h(F)\ge q(F)^\sigma`$ for every template with $`0\lt q(F)\lt 1`$.
- `beta_eq_iff`: $`\beta=7/4`$ if and only if $`h(F)\ge q(F)^5`$ for every template with $`0\lt q(F)\lt 1`$. `le_beta_of_template`: one template with ratio $`s\gt 1`$ gives $`\beta\ge 2-1/(s-1)`$.
- `Pn_le`: $`P_n\le(24/n)^{1/5}`$ for $`n\ge 1`$.
- `labels_lower_bound`: for every Latin square, template and $`m`$, the random-label selection with thinning probability $`1/(m+1)`$ gives

```math
R(L)\ \ge\ \frac{n^2 q(F)}{m+1}-\frac{n\binom n2 h(F)}{(m+1)^4}-\frac{2 I(L)\, h_I(F)}{(m+1)^4},
```

Here $`h_I(F)\le q(F)`$ is the intercalate density.
- `block_bound`: for $`t\ge 1`$ and a progression-free $`D\subseteq\mathbb Z/t\mathbb Z`$ of size $`d`$,

```math
R(L)\ \ge\ \frac{n^2 d}{t^2}-\frac{n\binom n2 d}{t^6}-\frac{2 I(L)\, d}{t^5}.
```

- `block_lower_bound`: for all large $`n`$, every Latin square with $`I(L)\le n^{11/4}`$ has $`R(L)\ge n^{7/4}\exp(-10\sqrt{\log n})`$. This is the lower half of the theorem of the [block construction note](LATIN-DEVIATIONS.md), for every square.
- `exponent_lower_bound`: for $`D\ge 0`$ and $`\eta\gt 0`$, every large Latin square with $`I(L)\le Dn^2`$ has $`R(L)\ge n^{\beta-\eta}`$. This is the first lower-bound assertion of the [exponent theorem](LATIN-EXPONENT.md).
- `profile_lower_bound`: every Latin square with $`I(L)\le n^2`$ has $`R(L)\ge n^2P_n/8`$. This is the lower bound of Theorem 1 in the [finite optimization note](LATIN-PROFILE.md), with $`c=1/8`$.

## The random square

`KwanSahSawhney` states Theorem 1.1 of Kwan, Sah and Sawhney: for every $`\varepsilon\gt 0`$, the probability that $`\lvert I(L)-n^2/4\rvert\le\varepsilon n^2`$ tends to one. It is not proved here and is an explicit hypothesis. From it:

- `block_lower_whp`: with probability tending to one, $`R(L)\ge n^{7/4}\exp(-10\sqrt{\log n})`$.
- `exponent_lower_whp`: for every $`\eta\gt 0`$, with probability tending to one, $`R(L)\ge n^{\beta-\eta}`$.
- `profile_lower_whp`: with probability tending to one, $`R(L)\ge n^2P_n/8`$.

The summary theorem combines the exponent range with the conditional lower bound.

**Lean excerpt**

```lean
theorem erdos810_typical_latin :
    (7 / 4 ≤ beta ∧ beta ≤ 9 / 5) ∧
      (KwanSahSawhney → ∀ η : ℝ, 0 < η →
        Tendsto (fun n : ℕ => prob n fun L => (n : ℝ) ^ (beta - η) ≤ R L) atTop (𝓝 1))
```

## Not covered

- Every upper bound for random squares: the $`Cn^{9/5}`$ bound and Lemmas 1 and 2 of the [direct counting proof](RANDOM-LATIN.md), which need the Brègman and van der Waerden permanent bounds; the upper bound of the exponent theorem, which uses the Saxton–Thomason containers; the upper half of Theorem 1 and Theorem 2 of the finite optimization note; and the exceptional-square count in Section 2 of the block construction note. Consequently the convergence in probability of $`\log R(L)/\log n`$ to $`\beta`$, and $`R(L)=\Theta(n^2P_n)`$, are only half proved.
- The matching examples with few bad rectangles in the exponent theorem and the consequences in Section 3 of the finite optimization note, apart from the bound $`P_n\le(24/n)^{1/5}`$ (`Pn_le`).
- The lower bound for every square, which uses the Duke–Lefmann–Rödl theorem on linear hypergraphs.
- The [matrix obstruction](COMMUTATION.md).
- Theorem 1.1 of Kwan, Sah and Sawhney, used as the hypothesis above.

## Differences from the written proofs

The intercalate term in `labels_lower_bound` and `block_bound` carries a factor 2 that the written bound does not have, because the count goes over ordered configurations. The block construction note writes the last term as $`I(L)/(n^2t^3)`$ inside the parenthesis. This changes only constants, and the asymptotic statements are as written. The block construction uses $`t=3\lceil n^{1/4}\rceil`$ and Behrend's sets in $`\mathbb Z/t\mathbb Z`$ from Mathlib, instead of the least odd $`t\ge 2n^{1/4}`$, and the constant in the exponent is $`C=10`$.
