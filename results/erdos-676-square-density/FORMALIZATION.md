# Lean formalization of the square-modulus density criterion

Two modules formalize all the numbered results of the [written proof](proof.md).

- `Erdos676SquareDensity` proves Theorem 1, together with the reciprocal-sum specializations of Erdős's question. [Lean source](../../lean/Conjectures/Erdos676SquareDensity.lean)
- `Erdos676Concentration` proves Theorem 2, Corollary 3 and Corollary 4. It imports the first module and uses its definitions and counting lemmas. [Lean source](../../lean/Conjectures/Erdos676Concentration.lean)

No published result is assumed, and there are no hypotheses standing in for the argument. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

# Theorem 1: the density criterion

## Definitions

- `Hit w a0 n m` means $n=a m^2+b$ for some $a\ge a_0$ and $0\le b\lt w_m$. This is condition (1).
- `Exceptions w a0` is the set of positive integers $n$ with no hit at any base $m\ge2$.
- `countUpTo S X` is the number of elements of $S$ in $`\{1,\ldots,X\}`$. `HasNatDensity S δ` says that `countUpTo S X / X` tends to $\delta$ as $X\to\infty$. This is the ordinary natural density.
- `ExceptionsPrinted v` is the exceptional set for Erdős's printed form: no representation $n=a m^2+b$ with $m\ge2$, $a\gt1$ and $0\lt b\lt v_m$.

The hypotheses are exactly those of Theorem 1: $a_0\ge1$, and $w_m\le m^2$ for $m\ge2$. The values $w_0$ and $w_1$ play no role. The series $\sum_{m\ge2}w_m/m^2$ is written as summability of $m\mapsto w_{m+2}/(m+2)^2$ over $m\ge0$.

## Main theorems

**Lean excerpt**

```lean
theorem erdos676_density_criterion (w : ℕ → ℕ) (a0 : ℕ) (ha0 : 1 ≤ a0)
    (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2) :
    ∃ δ : ℝ, HasNatDensity (Exceptions w a0) δ ∧
      (0 < δ ↔ (∀ m, 2 ≤ m → w m < m ^ 2) ∧
        Summable (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2))
```

The exceptional set has a natural density. The density is positive exactly when every width is proper and $\sum_{m\ge2}w_m/m^2$ converges.

**Lean excerpt**

```lean
theorem erdos676_almost_all_k_hits (w : ℕ → ℕ) (a0 : ℕ) (ha0 : 1 ≤ a0)
    (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (hdiv : ¬ Summable (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2)) (k : ℕ) :
    HasNatDensity
      {n | 1 ≤ n ∧ ¬ ∃ T : Finset ℕ, T.card = k ∧ ∀ m ∈ T, 2 ≤ m ∧ Hit w a0 n m} 0
```

If the series diverges, then for every fixed $k$ the positive integers without $k$ distinct hitting bases have density zero. `erdos676_density_one_k_hits` states the equivalent form: the integers with at least $k$ distinct hitting bases have density one.

## Erdős's specializations

- `erdos676_reciprocal_criterion U a0` uses width $u$ at each base $u\in U$ and width zero elsewhere, with $a\ge a_0$ and $0\le b\lt u$. The density exists. It is positive if and only if $\sum_{u\in U}1/u$ converges, and zero if and only if that sum diverges.
- `erdos676_printed_criterion v` covers the printed endpoints $a\gt1$ and $0\lt b\lt v_m$ for widths $v_m\le m^2+1$. The density exists, and it is positive if and only if every $v_m\le m^2$ and $\sum_{m\ge2}v_m/m^2$ converges. The proof shifts $n$ to $n-1$, takes width $v_m-1$ and $a_0=2$, and shows that the shift does not change natural density.
- `erdos676_printed_criterion_all_widths v` drops the cap: it gives the same conclusion for arbitrary widths $v_m$. The proof replaces $v_m$ by $\min(v_m,m^2+1)$, which leaves the printed exceptional set unchanged (`exceptionsPrinted_cap`), because offsets $1\le b\le m^2$ with $a\ge2$ already hit every $n\ge2m^2+1$. If some $v_m\gt m^2$, both sides of the criterion are false.
- `erdos676_printed_reciprocal_criterion U` is the case $v_u=u$ for $u\in U$, which is Erdős's question as printed: the density is positive if and only if $\sum_{u\in U}1/u\lt\infty$, and zero otherwise. Elements of $U$ below $2$ are ignored because bases are always at least $2$. They do not affect convergence either.

## How the proof follows the written argument

- **Convergent case.** For each cutoff $Y$ the cutoff exceptional set is eventually periodic modulo $(Y!)^2$, so it has a density (`exceptionsUpTo_hasDensity`). Hits at bases $m\gt Y$ number at most $X\sum_{m\gt Y}w_m/m^2$ in $[1,X]$ (`countUpTo_cutoff_le`). A Cauchy argument then gives the density (`exists_density_of_summable`). For positivity, every $n\equiv-1\pmod{(Y!)^2}$ avoids the bases up to $Y$. The relative density of later hits in that progression is bounded by the tail of the series, as in the written proof (`count_dvd_hit_le`, `density_pos_of_summable`). A full width $w_m=m^2$ leaves only finitely many exceptions (`density_zero_of_full`).
- **Divergent case.** This is the written proof's second-moment argument. `HitR` discards a hit when its quotient has a square divisor $s^2$ with $s\gt R$. The loss is at most $2(w_m/m^2)X/R$ (`count_loss_le`). If $\max(w_m,w_l)\le\gcd(m,l)^2$, two hits must share their offset, and two surviving hits force both reduced bases $m/g$ and $l/g$ to be at most $R$ (`hitR_pair_small`). The remaining pairs are bounded by $X(d_md_l+\min(w_m,w_l)g^2/(m^2l^2))$ plus a constant (`count_pair_le`), and these error terms are summed by `sum_c2_le` and the weight bound `sum_c4_le`. `second_moment` collects the result, and Chebyshev's inequality finishes the proof (`fewHits_density_zero`).

The formal estimates differ from the written ones only in bookkeeping. Each finite family of bases is fixed while $X\to\infty$, so the endpoint errors are constants. The integral in (5) is replaced by one threshold $t$: pairs with $g^2\lt t\max(w_m,w_l)$ cost $tM^2$, and the others cost at most $6M/t$. For pairs with a forced common offset, the bound $2M\log R$ in (6) is replaced by $R^2M$. With $M=\sum_{m\in I}w_m/m^2$, `second_moment` states

```math
\sum_{n=1}^{X}\left(Z(n)-M\right)^2\le X\left(M+R^2M+tM^2+\frac{6M}{t}+\frac{4M^2}{R}\right)+C_I ,
```

where $Z(n)$ counts the truncated hits at bases in $I$. Choosing $t$ small, $R$ large and then $M$ large gives relative variance below any $\varepsilon$, which is all that Theorem 1 needs.

These estimates suffice for Theorem 1 but not for Theorem 2, because the additive constant called $`C_I`$ in this display depends on $`I`$, $`R`$ and $`t`$ in an unspecified way. (In Theorem 2 the notation $`C_I(n)`$ means the number of hits.) The second module proves the uniform version.

# Theorem 2 and Corollaries 3 and 4

## Definitions in the second module

- `dens w m` is $`d_m=w_m/m^2`$.
- `hitCount w a0 I n` is $`C_I(n)`$, the number of $`m\in I`$ with a hit (1).
- `UniformResidues μ z` says that $`z`$ gives a residue $`z_h(\omega)`$ in `ZMod h` for every $`h\ge1`$, with three properties. Each event $`z_h=a`$ is measurable. Each residue $`a`$ modulo $`h`$ has measure exactly $`1/h`$. If $`h`$ divides $`k`$, then $`z_k`$ reduces to $`z_h`$.
- `ProfiniteInt` is the set of families $`(x_h)_{h\ge1}`$ in the product of all `ZMod h` that are consistent under divisibility. It is a closed subgroup of a compact group. `ProfiniteInt.haar` is its normalized Haar measure, and `ProfiniteInt.residue h` is reduction modulo $`h`$.

## Theorem 2

**Lean excerpt**

```lean
theorem erdos676_concentration (a0 : ℕ) (ha0 : 1 ≤ a0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (I : Finset ℕ) (w : ℕ → ℕ) (η : ℝ),
      1 ≤ X → I ⊆ Icc 2 Y → (∀ m ∈ I, w m ≤ m ^ 2) → 1 ≤ ∑ m ∈ I, dens w m →
      0 < η → η ≤ 1 →
      (((Icc 1 X).filter (fun n =>
          η * ∑ m ∈ I, dens w m ≤ |(hitCount w a0 I n : ℝ) - ∑ m ∈ I, dens w m|)).card : ℝ) ≤
        C * X / η ^ 2 * (Real.log (2 + ∑ m ∈ I, dens w m) / (∑ m ∈ I, dens w m) +
          (∑ m ∈ I, (w m : ℝ)) ^ 2 / (X * (∑ m ∈ I, dens w m) ^ 2))
```

This is the estimate (2) multiplied by $`X`$. The constant is chosen after $`a_0`$ and before all other data. The proof gives $`C=8a_0+152`$. `erdos676_concentration_cutoff` inserts $`W\le Y^2M`$, so that the second error term becomes $`Y^4/X`$.

`second_moment_uniform` is the estimate (7) with explicit constants, as a sum over $`1\le n\le X`$. It holds for every $`R\ge1`$ and every finite family of bases, without the condition $`M\ge1`$.

## Corollary 3

**Lean excerpt**

```lean
theorem erdos676_strong_law_profinite (w : ℕ → ℕ) (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (hM : Tendsto (fun Y => ∑ m ∈ Icc 2 Y, dens w m) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ z ∂ProfiniteInt.haar, ∃ K : ℝ, ∀ Y : ℕ,
      |(((Icc 2 Y).filter (fun m => (z.residue (m ^ 2)).val < w m)).card : ℝ) -
          ∑ m ∈ Icc 2 Y, dens w m| ≤
        K * (√(∑ m ∈ Icc 2 Y, dens w m) *
          Real.log (2 + ∑ m ∈ Icc 2 Y, dens w m) ^ (2 + ε))
```

For each $`\varepsilon\gt0`$ and almost every $`z`$ there is one constant $`K`$, depending on $`z`$ and $`\varepsilon`$, that works for **every** cutoff $`Y`$, including those with $`M_Y\lt1`$. When $`M_Y=0`$ all widths up to $`Y`$ vanish and both sides are zero.

`strong_law_uniformResidues` is the same statement for any measure space with a family satisfying `UniformResidues`. `ProfiniteInt.uniformResidues` proves that Haar measure satisfies it, so the random variable exists and is not a hypothesis. The written proof describes the variable by independent uniform digits. Lean uses Haar measure on consistent residues instead and does not prove the digit description. The argument only needs uniform, consistent reductions.

## Corollary 4

**Lean excerpt**

```lean
theorem erdos676_metric (h : ℕ → ℕ) (hinj : Function.Injective h) (hpos : ∀ i, 0 < h i)
    (δ : ℕ → ℝ) (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, δ i ≤ 1)
    (hS : Tendsto (fun N => ∑ i ∈ range N, δ i) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x : ℝ, ∃ K : ℝ, ∀ N : ℕ,
      |(((range N).filter (fun i => Int.fract ((h i : ℝ) ^ 2 * x) < δ i)).card : ℝ) -
          ∑ i ∈ range N, δ i| ≤
        K * (√(∑ i ∈ range N, δ i) * Real.log (2 + ∑ i ∈ range N, δ i) ^ (2 + ε))
```

The distinct positive integers $`h_i`$ come in any order, the $`\delta_i`$ are arbitrary reals in $`[0,1]`$, and "almost every" refers to Lebesgue measure on the real line. Indices start at $`0`$, so `range N` is the first $`N`$ terms. One $`K`$, depending on $`x`$ and $`\varepsilon`$, works for every $`N`$.

## How the second module follows the written argument

- **Pairs.** The integral in (5) is replaced by a sum over the thresholds $`t=2^{-k}`$ (`dyadic_threshold`, `sum_roomErr_le`), using the weight bound of the first module at each threshold. For (6), `count_same_le` counts the common offsets and `sum_sameErr_le` sums over the larger reduced base $`v\le R`$, which gives the factor $`1+\log R`$.
- **Maximal inequality.** `maximal_inequality` is the bin argument, with the dyadic decomposition proved directly in `dyadic_chain`. It uses $`2^{j+1}`$ bins, so that mass exactly $`2^j`$ needs no separate case.
- **Residues.** The written proof truncates the residue tests themselves. Lean applies the maximal inequality to truncated hits of integers $`1\le n\le X`$ and lets $`X\to\infty`$ through multiples of a common multiple $`L`$ of the squares. The tests are periodic modulo $`L`$, and the endpoint errors disappear in the limit. The result is `residue_maximal`, a bound for the residues modulo $`L`$ with no truncation in its statement.
- **Borel–Cantelli.** `strong_law_of_maximal` turns the finite estimates into an almost sure bound. It serves both corollaries.
- **Real numbers.** `rational_maximal` is the change of variables $`z_0=\lfloor L^2x\rfloor`$ for widths with a common denominator. `real_maximal` approximates general widths from below inside each finite estimate, with total error at most $`1`$ in the expected count and a small exceptional measure. The written proof makes one approximation for the whole sequence and uses Borel–Cantelli a second time. Integer translations extend the result from the unit interval to the real line.

# Not covered

- The description of a random profinite integer by independent uniform digits, as explained under Corollary 3.
- The comparison with the Duffin–Schaeffer route in [the audit](audit.md).

# Checking

Build the modules under the default lakefile settings, which include `-M4500`:

```text
cd lean && lake build Conjectures.Erdos676SquareDensity Conjectures.Erdos676Concentration
```

`lake env lean -DwarningAsError=true` also succeeds on both files. `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for every main theorem above.
