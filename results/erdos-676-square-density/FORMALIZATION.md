# Lean formalization of the square-modulus density criterion

The module `Erdos676SquareDensity` formalizes [Theorem 1](proof.md) completely, together with the reciprocal-sum specializations of Erdős's question. Everything is proved from elementary counting in Lean. No published result is assumed, and there are no hypotheses standing in for the argument. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/Erdos676SquareDensity.lean)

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

## Not covered

- Theorem 2, the uniform estimate (2) with error $\log(2+M)/M+W^2/(XM^2)$ for $I\subseteq[2,Y]$ with $Y$ allowed to grow with $X$, is not formalized in that form. `second_moment` is a weaker estimate for a fixed finite family, with an unspecified constant $C$ that depends on $I$, $R$ and $t$, and it should not be described as Theorem 2.
- Corollary 3 (strong law for random profinite integers) and Corollary 4 (one-sided approximation by square denominators for Lebesgue-almost every real) are not formalized.
- The comparison with the Duffin–Schaeffer route in [the audit](audit.md) is not formalized.

## Checking

Build the module under the default lakefile settings, which include `-M4500`:

```text
cd lean && lake build Conjectures.Erdos676SquareDensity
```

`lake env lean -DwarningAsError=true Conjectures/Erdos676SquareDensity.lean` also succeeds. `#print axioms` reports `[propext, Classical.choice, Quot.sound]` for every main theorem above and for `second_moment`. The module is not yet imported by `lean/Conjectures.lean`.
