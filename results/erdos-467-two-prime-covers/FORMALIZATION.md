# Lean formalization: two-colour prime covers

Source: [`Erdos467TwoPrimeCovers.lean`](../../lean/Conjectures/Erdos467TwoPrimeCovers.lean) and its submodules in [`Erdos467TwoPrimeCovers/`](../../lean/Conjectures/Erdos467TwoPrimeCovers/). Namespace `Erdos467TwoPrimeCovers`.

**Status: partial.** The combinatorial and elementary analytic parts are proved. Two deep analytic inputs are explicit hypotheses: the smooth-number bound (a published theorem) and the tradeoff inequality (3), which is a theorem of the written note. The lower bound of the middle-prime theorem, also from the note, is a hypothesis as well. It is stated as a proposition and not proved. The build uses no `sorry` and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

A `System` colours each prime red (`true`) or blue (`false`) and picks a class `res p`. `CoverableBoth x y` says that some system on the primes up to $`x`$ hits every $`1 \le n \le y`$ in both colours. `H x` is the largest such $`y`$. `missCount S N X` counts the pairs $`(n, C)`$ with $`1 \le n \le X`$ and no hit of colour $`C`$ at $`n`$ from the primes up to $`N`$. `Erdos467` is the open problem on the convention $`1 \le n \lt x`$. `erdos467_iff_H` proves it is equivalent to $`H(x) \ge x - 1`$ for all large $`x`$. The convention $`0 \le n \lt x`$ of Formal Conjectures is `Erdos467Zero`, which says $`H(x) \ge x`$; `erdos467_of_zero` shows that it implies `Erdos467`.

## Named hypotheses

- `SmoothNumberBound` (de Bruijn, Rankin; Hildebrand and Tenenbaum 1993). For every $`\varepsilon \gt 0`$ there is $`u_0`$ such that $`\Psi(x, x^{1/u}) \le x e^{-(1-\varepsilon) u \log u}`$ whenever $`x \ge 1`$, $`u \ge u_0`$ and $`x^{1/u} \ge \max(2, (\log x)^2)`$. The condition $`x^{1/u} \ge 2`$ is needed: for $`x = 1`$ the count is one and the bound would fail.
- `MiddleLowerBound B`. This is the lower half of the middle-prime theorem: restricted systems leave at least $`\kappa X U / T`$ misses.
- `TradeoffInequality`. This is the theorem (3) of the tradeoff page, for every family satisfying (1) and (2) with some $`\theta \lt 1`$. The constant $`K`$ enters through its eventual upper bounds $`\kappa`$.

## Smooth split

- `smooth_split` (assuming `SmoothNumberBound`). There is $`c \gt 0`$ such that for all large $`x`$, `CoverableBoth x y` holds whenever $`y \le c x \log_3 x / \log_2 x`$. `smooth_split_explicit` gives $`c = 1/800`$.
- `smooth_split_H` states the same bound for $`H(x)`$. This is the README bound $`H(x) \gg x/U(x)`$.
- `repair` proves the one-point repair step. `exists_split` proves the averaging and Mertens bound for the split. It uses `dprod_le` from the Erdős 450 development. `le_H_iff` proves that $`H`$ is well defined.

The construction uses $`u = 4\log_2 x/\log_3 x`$ and $`y_0 = \lfloor x/(100u) \rfloor`$. The primes in $`(y_0, x]`$ do the repairs. This replaces the written choice of $`(x/2, x]`$, so Chebyshev's bounds suffice in place of the prime number theorem.

## Middle-prime obstruction

`MiddleRestricted B X δ c S` is the restriction on the band $`X^\delta \lt p \le X/\exp(\exp(cU))`$. For each colour, the classes in the band are roots of one primitive form $`a n + b`$ with $`1 \le a \le B`$ and $`\min_{1 \le n \le X} |a n + b| \le \sqrt X`$.

- `middle_upper` (assuming `SmoothNumberBound`). For every $`B \ge 1`$, $`\delta \gt 0`$ and $`c`$, for all large $`X`$ some restricted system has at most $`18 X U/T`$ misses.
- `middle_cutoff_upper` (same hypothesis). For all large $`X`$, the primes up to $`\lfloor 100 X U \rfloor`$ cover $`[1,X]`$ twice with a restricted system.
- `middle_cutoff_lower` (assuming `MiddleLowerBound B`). Some $`\kappa \gt 0`$ has the following property for all large $`X`$: every cutoff $`N`$ that works for a restricted system satisfies $`N \ge \kappa X U`$.
- `card_hits_le_one` and `missIn_le_card_of_cover` prove one-point capacity: a prime above $`X`$ hits at most one point of $`[1,X]`$.
- `missIn_le_pred_add_two` proves that discarding one endpoint saves at most two misses.
- `one_subgroup_eq_top` proves that a group is not a union of two proper subgroups.

## Balanced partitions

`Admissible`, `Dmax` and `Adiam` formalize $`D(h)`$ and $`A(k)`$.

- `adiam_le_iff`. For $`h \ge 1`$, $`A(k) \le h - 1`$ holds exactly when $`D(h) \ge k`$.
- `intersection_bound`. Suppose every prime up to $`X`$ is red or blue and $`\ell \le X`$. Then the following holds.

```math
\ell \, D_R(h) \, D_B(h) \le D(\ell)\,(h+\ell-1)^2
```

- `K_ge_of_covers` (assuming `TradeoffInequality`). Assume (1) and (2), and assume the normalized misses are frequently below every $`\varepsilon`$. Then no $`\kappa \lt 4/\pi`$ eventually bounds $`D(h)\log h/h`$, that is, $`K \ge 4/\pi`$.
- `diam_of_K_ge`. If $`K \ge 4/\pi`$, then for every $`\varepsilon \gt 0`$ there are arbitrarily large $`k`$ with $`A(k) \le (\pi/4+\varepsilon) k \log k`$.
- `K_le_one_of_diam`. If $`A(k) \ge (1-o(1)) k\log k`$, then $`K \le 1`$.
- `misses_of_K_le_one` (assuming `TradeoffInequality`). Assume (1), (2) with $`\theta \lt 1`$, and $`K \le 1`$. Then every choice of residues misses at least $`cX/(\log X)^\theta`$ colour hits for large $`X`$ in the family.

**Lean excerpt**

```lean
theorem diam_of_K_ge (hK : ∀ κ < 4 / π, ¬ ∀ᶠ h : ℕ in atTop, (Dmax h : ℝ) * Real.log h / h ≤ κ) :
    ∀ ε > 0, ∃ᶠ k : ℕ in atTop, (Adiam k : ℝ) ≤ (π / 4 + ε) * k * Real.log k
```

## Not formalized

- The proof of the smooth-number bound.
- The lower bound for misses in the middle-prime theorem: the sieve, the large sieve, the prime number theorem in progressions and the Matomäki–Shao input.
- The proof of (3): the half-dimensional sieve with moving prime sets and the error comparison.
- The examples that need the prime number theorem. These are that a density-half partition satisfies (1) and (2), the bound $`D(h) \ge (1+o(1))h/\log h`$, and the converse $`K = 1 \Rightarrow A(k) \sim k\log k`$.
- The $`X\sqrt T`$ example, which is conditional on the tuple prediction.
- The uniform consequence with the upper limit $`\pi/4`$. Its ingredient `intersection_bound` is proved.
