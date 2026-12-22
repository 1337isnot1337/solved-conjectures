# Lean formalization of the sharp divisor bounds

This page covers the theorem in [proof.md](proof.md): the upper limit, the logarithmic mean, the comparison function $`B(x)`$ with its two-sided series bound, and the summability of the exceptional set. The module proves all of these for every hereditary admissibility condition, then specializes them to Erdős problem 301. It assumes no external theorem; Mertens-type product bounds, Rankin's trick and the upper-bound sieve are all proved in the module.

[Lean source](../../lean/Conjectures/Erdos301Density.lean) · [supporting modules](../../lean/Conjectures/Erdos301Density/)

## Definitions

- `Hereditary P` is the hypothesis of the written theorem for a predicate `P : Finset ℕ → Prop`. The empty set is admissible, admissibility passes to subsets, and dividing every member of an admissible set of positive integers by a common positive divisor `d` keeps the image admissible.
- `fmax P x` is the largest size of an admissible subset of $`\{1,\dots,x\}`$. Theorem `fmax_spec` shows that it is attained and bounds every admissible subset.
- `gM P M t` is $`g_M^*(t)`$, the largest admissible size among the divisors of $M$ up to $t$. `Dfac M` is $`D_M=\prod_{p^e\parallel M}(1-p^{-1})/(1-p^{-e-1})`$.
- `Bbound P M` is the finite divisor bound (1), $`B_M=D_M\sum_{a\mid M}(g_M^*(a)-g_M^*(a-1))/a`$.
- `Cinf P` is the infimum of `Bbound P M` over the positive integers $M$. It is defined as this infimum, not as the upper limit.
- `unitFree A` says that no $`a\in A`$ and $`B\subseteq A\setminus\{a\}`$ with $`|B|\ge 2`$ satisfy $`1/a=\sum_{b\in B}1/b`$ in $`\mathbb Q`$. These are the forbidden relations of Erdős problem 301: the denominators are distinct members of the set and $`k\ge 2`$.
- `hR P p t` is $`h_p(t)=\sum_j g_{p-1}(\lfloor t/p^j\rfloor)-g_p(t)`$ at an integer $t$, where `gs P y t` is $`g_y(t)`$, the largest admissible size among the integers up to $t$ whose prime factors are at most $y$. `dprod p` is $`d_p=\prod_{q\le p}(1-1/q)`$.
- `Bfun P x` is the comparison function (6) written in the variable $`x=e^X`$, for real $x$:

```math
 B(x)=c_1-\sum_{p\le x}d_p\int_1^x h_p(\lfloor t\rfloor)\,\frac{dt}{t^2}.
```

  Here $`c_1`$ is `Bbound P 1`. The integral may start at $1$ because $`h_p`$ vanishes below $p$.
- `Kker` is the explicit absolute constant $`30e^5+Z+(1+Z)e^4+4e^4`$ with $`Z=e^{16}\exp(e^{16})`$.

## Main theorems

Each general theorem takes `hP : Hereditary P`.

- `limsup_fmax_div_eq_Cinf`: the upper limit of $`f(n)/n`$ equals `Cinf P`. The helper `eventually_le_and_frequently_ge` gives the elementary form: for every $`\varepsilon\gt0`$, eventually $`f(n)/n\le C+\varepsilon`$, and $`f(n)/n\ge C-\varepsilon`$ holds for infinitely many $n$.
- `log_mean_abs_dev_tendsto_zero`: the logarithmic mean of $`|f(n)/n-C|`$ tends to $0$.
- `sum_pos_dev_le`: for every $`N_0`$,

```math
 \sum_{n=2}^{N_0}\frac{\max(0,\ C-f(n)/n)}{n\log n}\le K_{\mathrm{ker}} .
```

  The constant does not depend on the admissibility condition. `summable_pos_dev` states the resulting convergence.
- `comparison_function`: $`B(x)`$ is nonincreasing in the real variable $x$, tends to $C$, and at an integer $N$ equals the finite sum

```math
 B(N)=c_1-\sum_{p\le N}d_p\sum_{1\le t\lt N}\frac{h_p(t)}{t(t+1)} .
```

- `sum_abs_sub_Bfun_le`: for every $`N_0`$,

```math
 \sum_{n=2}^{N_0}\frac{|f(n)/n-B(n)|}{n\log n}\le 2K_{\mathrm{ker}}+2 .
```

  The constant is again absolute. `summable_abs_sub_Bfun` states the convergence.
- `summable_exceptional`: for every $`\varepsilon\gt0`$, the series of $`1/(n\log n)`$ over the $`n\ge2`$ with $`|f(n)/n-C|\ge\varepsilon`$ converges.
- `unitFree_hereditary` checks the hypotheses for Erdős 301. Dividing all denominators by $d$ multiplies every reciprocal by $d$ and preserves each relation. The specializations are `erdos301_limsup`, `erdos301_log_mean`, `erdos301_summable_exceptional`, `erdos301_sum_pos_dev_le`, `erdos301_comparison_function` and `erdos301_sum_abs_sub_Bfun_le`.
- `avoidsDilates_hereditary` checks the hypotheses for avoiding all positive integer dilates of any collection of nonempty finite patterns, so the general theorems apply there too.

**Lean excerpt**

```lean
theorem limsup_fmax_div_eq_Cinf :
    Filter.limsup (fun n : ℕ => (fmax P n : ℝ) / n) atTop = Cinf P

theorem log_mean_abs_dev_tendsto_zero :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, |(fmax P n : ℝ) / n - Cinf P| / n) /
      Real.log N) atTop (𝓝 0)

theorem comparison_function :
    Antitone (Bfun P) ∧ Tendsto (Bfun P) atTop (𝓝 (Cinf P)) ∧
      ∀ N : ℕ, Bfun P N = Bbound P 1 - ∑ p ∈ Nat.primesLE N,
        dprod p * ∑ t ∈ Finset.Ico 1 N, hR P p t / ((t : ℝ) * (t + 1))

theorem sum_abs_sub_Bfun_le (N₀ : ℕ) :
    ∑ n ∈ Finset.Icc 2 N₀, |(fmax P n : ℝ) / n - Bfun P n| / (n * Real.log n) ≤
      2 * Kker + 2

theorem summable_exceptional {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ =>
      if 2 ≤ n ∧ ε ≤ |(fmax P n : ℝ) / n - Cinf P| then 1 / (n * Real.log n) else 0)
```

## Proof route

Sections 1–3 follow the ideas of the written proof, with sums in place of integrals and finite moduli in place of its smooth cutoffs:

- `hasDens_base` proves that the bases of $M$ have density $`D_M`$.
- `FM_tendsto` and `eventually_fmax_le` give the upper bound.
- The comparison lemma `gap` handles two compatible moduli.
- `main_ineq` takes the second modulus to be a large multiple of every integer up to $Z$. It bounds $`\sum_{t\le Z}(F_M(t)-f(t))/(t(t+1))`$ by $`(B_M-C)e^4(1+\log Z)`$.

Sections 4–6 take three steps:

1. `fmax_ge` proves $`f(N)\ge c_1N-\sum_{p\le N}\sum_b h_p(\lfloor N/b\rfloor)`$ from the smooth and rough decomposition.
2. `chain_total` proves $`\sum_{p\le N}d_p\sum_{t\le N}h_p(t)/(t(t+1))\le c_1-C`$ by telescoping the moduli $`\prod_{q\le y}q^N`$.
3. The kernel estimate `kernel` bounds the rough-number counts in the intervals $`(N/(t+1),N/t]`$. It uses Rankin's trick on short ranges and on long ranges the grouped Brun sieve `sieve_upper`, whose error term is $`p^{4A+4}`$.

The two-sided bound uses `Bcmp_sub_eq`, an exact formula for $`B(n)-f(n)/n`$ from (5) and (6). It contains the extra step $`B(n)-B(n+1)`$, whose sum telescopes and is absorbed in the constant. Up to that step, the kernel estimate bounds the positive part of $`B(n)-f(n)/n`$. The written proof bounds the other side with a lower-bound sieve; the module instead bounds the signed sum of $`f(n)/n-B(n)`$ in `kernel_rev`. That step needs only the elementary inequality `harm_le`,

```math
 d_p\sum_{n\le L}\frac1n\le\sum_{b\in R_p,\ b\le L}\frac1b ,
```

and partial summation. The absolute value is then $`2r_+-r`$ with $`r=B(n)-f(n)/n`$.

## Not covered

- The coefficients of the smooth-cutoff argument, with their monotone convergence to $`C`$ and the equality in (4), are not stated. Only the inequality `chain_total` is proved.
- The remark that $`B`$ is rational at integers is not stated. `erdos301_comparison_function` states monotonicity and the limit; the finite sum follows from `comparison_function` with `unitFree_hereditary`.
- The remark that the ordinary limit can fail for some hereditary conditions is not formalized.
- Out of scope, and not covered:
  - [tree-removal.md](tree-removal.md) and its audit;
  - the [crossing](crossing/), [four](four/) and [transfer](transfer/) notes;
  - the [ordinary](ordinary/) notes, including the $`179/240`$ and $`3/4`$ upper bounds for $C$.
- The Python finite checks in this directory are not replayed in Lean.
