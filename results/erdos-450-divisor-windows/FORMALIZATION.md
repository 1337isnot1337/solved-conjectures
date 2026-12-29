# Lean formalization of the uniform divisor-window order

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3856) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

This page covers the module for [the written proof](UNIFORM-WINDOW-ORDER.md). The status is **partial**: the module derives both theorems of the note from two published estimates of Ford, which it assumes as named hypotheses. Everything else, including the uniform rough-number sieve, is proved in Lean.

The final statement is `Erdos450DivisorWindows.uniform_density_and_log_threshold`. Under the hypotheses `FordDivisorLogSum` and `FordCorollary2Lower`, its conclusion is the statement of the formalization goal `integrations/prove2me/missions/erdos-450-divisor-windows/goal.lean`. The definitions used by the goal appear in `Erdos450DivisorWindows.Defs`:

- `Marked n m`: $`m`$ has a divisor $`d`$ with $`n \lt d \lt 2n`$.
- `openDensity n x y` and `halfOpenDensity n x y`: the number of marked integers in $`(x,x+y)`$ with $`x`$ natural, or in $`(x,x+y]`$ with $`x`$ real, divided by $`y`$.
- `worstDensity n y`: the supremum $`D_n(y)`$ over natural starts.
- `windowScale n y`: $`H=\min(n,y/n)`$.
- `densityOrder`: $`F(H)=(\log H)^{-\delta}(\log\log H)^{-3/2}`$.
- `logThresholdOrder`: $`U(\epsilon)=\epsilon^{-1/\delta}(\log(1/\epsilon))^{-3/(2\delta)}`$.
- `IsWindowThreshold n ε Y`: $`Y`$ is the least positive $`t`$ such that $`D_n(y)\le\epsilon`$ for every $`y\ge t`$.

## Statements

`density_bounds` is (1). There are $`c,C>0`$ and $`H_0>e`$ such that, for all positive $`n,y`$ with $`H\ge H_0`$,

```math
cF(H)\le \text{openDensity}(n,0,y)\le D_n(y)\le CF(H),
```

and also $`\text{halfOpenDensity}(n,x,y)\le CF(H)`$ for every real $`x\ge0`$. The upper half alone is `density_upper`, which assumes only `FordDivisorLogSum`. That theorem also bounds the open window at every natural start.

`log_threshold_order` is (2). There are $`a,b>0`$ and $`0\lt\epsilon_0\lt1`$ such that, for every $`\epsilon\in(0,\epsilon_0]`$, there is $`N\ge1`$ such that every $`n\ge N`$ has a least threshold $`Y`$ satisfying

```math
aU(\epsilon)\le\log(Y/n)\le bU(\epsilon).
```

Lean proves existence of the least threshold in this range using `Nat.find`.

`log_threshold_order_uniform` gives (2) in the simultaneous range of the [review](REVIEW.md). There are $`K>0`$ and $`0\lt\epsilon_0\lt1`$ such that the same bounds hold for all $`n\ge3`$ with $`KF(n)\le\epsilon\le\epsilon_0`$. They hold for the least threshold for $`D_n(y)\le\epsilon`$ and for the one with strict inequality.

## The two assumed inputs

`FordDivisorLogSum` asserts that there are constants $`C`$ and $`y_0`$ such that, for real $`y\ge y_0`$,

```math
\sum_{a\in P(2y)}\frac{L(a)}{a}\le C\,\frac{(\log y)^{2-\delta}}{(\log\log y)^{3/2}} .
```

Here $`P(x)`$ is the set of squarefree positive integers with every prime factor at most $`x`$ (`fordP`, characterized by `mem_fordP`). $`L(a)`$ is the Lebesgue measure of the union of $`[\log d-\log2,\log d)`$ over the divisors $`d`$ of $`a`$ (`divisorLogLength`). This is the bound on $`\sum_k T_k(y)`$ at the end of §3 of [Ford's paper on integers with a divisor in a dyadic interval](https://ford126.web.illinois.edu/wwwpapers/hxy2y.pdf), from Lemmas 3.5 and 3.6, after Stirling's formula.

`FordCorollary2Lower` is the lower half of Corollary 2 in [Ford, The distribution of integers with a divisor in a given interval](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf), with $`c=2`$. There is $`c>0`$ such that for all real $`x,y`$ with $`1\le y\le x/2`$, writing $`Y=\min(y,x/y)+3`$,

```math
\frac{c\,x}{(\log Y)^{\delta}(\log\log Y)^{3/2}}\le H(x,y,2y).
```

$`H(x,y,z)`$ is `fordH`, the number of $`m\le x`$ with a divisor in $`(y,z]`$. Both hypotheses are defined in [the definitions file](../../lean/Conjectures/Erdos450DivisorWindows/Defs.lean).

**Lean excerpt**

```lean
def FordCorollary2Lower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, 1 ≤ y → y ≤ x / 2 →
    c * x / (Real.log (min y (x / y) + 3) ^ fordDelta *
      Real.log (Real.log (min y (x / y) + 3)) ^ ((3 : ℝ) / 2)) ≤ fordH x y (2 * y)
```

For the first estimate, the proof of the [upper bound in (1.1)](https://ford126.web.illinois.edu/wwwpapers/hxy2y.pdf#page=11) sums the bounds on $`T_k(y)`$ over all $`k`$, including $`T_0(y)=\log 2`$. For the second, take the interval multiplier $`2`$ in [Corollary 2](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=6). Its lower endpoint condition becomes $`y\ge1`$. The positive constant in `FordCorollary2Lower` is the implied lower-bound constant, independent of $`x`$ and $`y`$.

## What is proved

- `rough_count_le`: input 1 of the note. For $`z\ge2`$, an interval $`(u,v]`$ with natural endpoints and $`v-u\ge z^{100}`$ contains at most $`C_r(v-u)/\log z`$ integers with no prime factor at most $`z`$, for an absolute $`C_r`$. It is derived from the Brun-type sieve `Erdos301Density.sieve_upper`.
- `divisorLogLength_mul_le`: (4), $`L(uv)\le\tau(u)L(v)`$, with no coprimality assumption.
- `smooth_sum_le_sf` and `smooth_sum_le`: the extension of (3) to all smooth integers. Every finite sum of $`L(a)/a`$ over $`z`$-smooth $`a`$ is at most $`e^5`$ times Ford's squarefree sum. The proof writes $`a=q^2c`$ with $`c`$ squarefree, in place of the note's powerful part. An Euler product bounds $`\sum\tau(q^2)/q^2`$. `smooth_sum_le_three` is (3) for every integer $`z\ge3`$, as in the note.
- `sum_mul_log_le`: (5), with constant 12.
- `local_bound`: (6). For natural $`u`$, the count of marked $`m\in(u,u+y]`$ whose $`z`$-smooth part is exactly $`a`$ is at most $`C_6\,yL(a)/(a(\log z)^2)`$ when $`4az^{100}\le n`$ and $`2anz^{100}\le y`$.
- `marked_subset` and `card_marked_le`: the stopping decomposition of §3.
- `sum_logpow_loglog_le`: the prime sum of §3. It halves the range of $`\log p`$ in place of the note's dyadic bands and splits at $`\log p=\sqrt T`$ for the double logarithm.
- `marked_count_upper`, `lower_bound`, `threshold_order`: the upper bound, the lower bound and the inversion. The parameters are $`P=\lfloor e^{\ell/1000}\rfloor`$, with discard and stopping thresholds $`e^{\ell/8}`$ and $`e^{\ell/4}`$, where $`\ell=\log H`$.

## Not covered

The two Ford estimates are not proved, so the main theorems are conditional. No constants are computed. The critical transition and the exact threshold lie outside the note's scope and are not claimed here. All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/Erdos450DivisorWindows.lean)
