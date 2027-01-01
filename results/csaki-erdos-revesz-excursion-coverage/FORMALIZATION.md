# Lean formalization of the excursion coverage test

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) used Claude Opus 5.6 to formalize the answers to [Questions 1 and 2 of Csáki, Erdős and Révész](https://users.renyi.hu/~p_erdos/1985-19.pdf#page=3) in [#4006](https://github.com/1337isnot1337/solved-conjectures/pull/4006). The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/PROOF.md) is by OpenAI Codex and Cinna Davis.

The Lean development proves every result stated in Section 1 of the [written proof](PROOF.md): the coverage test for arbitrary deterministic counts, the strict failures when it fails, the test for nondecreasing counts, the threshold at 3/2, and the answer to Question 2. No published theorem is assumed.

[Main Lean source](../../lean/Conjectures/ExcursionCoverage.lean) · [supporting modules](../../lean/Conjectures/ExcursionCoverage/)

## What the definitions model

They are in [the definitions file](../../lean/Conjectures/ExcursionCoverage/Defs.lean).

- `IsFairWalk P X` says that the integer-valued random variables $`X_0,X_1,\ldots`$ on a probability space are measurable and independent, and that each takes the values $`1`$ and $`-1`$ with probability $`1/2`$. The position after $`n`$ steps is `S`. The theorems hold for every such walk. `path X ω` is its step sequence at the sample point `ω`.
- `pieces` is the multiset of piece lengths at time $`n`$, namely the distances between successive returns to zero and the length of the last, possibly unfinished, piece. `L x i n` is the $`i`$th largest length with multiplicity, or zero if there are fewer pieces. `H x k n` is the sum of the $`k`$ largest and `R x k n` is $`n`$ minus that sum.
- `F`, `B`, `rho`, `rate` and `w` are the functions $`F`$, $`B`$, $`\rho`$, $`I`$ and $`w_k(x)`$ of the written proof. `rho` is defined as an infimum over $`s>0`$ with $`B(s)\lt 1`$.
- `N f k` is the number $`N_k`$ of distinct values of $`\lfloor k\log n\rfloor`$ over $`n\ge1`$ with $`f(n)=k`$, possibly infinite.
- `blockMin f j` is the least count $`b_j`$ at a time $`n\ge1`$ with $`j\le\log n\lt j+1`$.
- `CoverageTest f x` says that the counts are eventually positive and that $`\sum_{k\ge1}N_kw_k(x)`$ is finite, as a sum in $`[0,\infty]`$.

## Main theorems

Throughout, $`f`$ is any function from the natural numbers to the natural numbers and $`0\lt x\lt 1`$, unless stated otherwise.

- `coverage_iff` is display (1). Almost surely, $`H_{f(n)}(n)\ge(1-x)n`$ for all sufficiently large $`n`$ if and only if `CoverageTest f x` holds.
- `eventually_covered` and `failures_infinitely_often` are the two halves. If the test fails, then $`R_{f(n)}(n)>xn`$ for infinitely many $`n`$, almost surely.
- `covered_of_one_le` states that for $`x\ge1`$ coverage holds for every path, count and time.
- `monotone_test` is display (2). If the counts are eventually positive and eventually nondecreasing, the test is equivalent to convergence of the following series.

```math
\sum_{n\ge1}\frac{\sqrt{f(n)}}{n}\,e^{-I(x)f(n)}
```

- `threshold` takes any real $`b`$ and any $`f`$ that satisfies the following formula for all sufficiently large $`n`$.

```math
f(n)=\left\lfloor\frac{\log\log n+b\log\log\log n}{I(x)}\right\rfloor
```

  If $`b>3/2`$, coverage holds for all large $`n`$, almost surely. If $`b\le3/2`$, including $`b=0`$ and $`b=3/2`$, strict failures occur infinitely often, almost surely.
- `fraction_tendsto_one_iff` is display (3). Almost surely, $`H_{f(n)}(n)/n`$ tends to one if and only if $`\sum_{j\ge0}e^{-cb_j}`$ converges for every $`c>0`$.

**Lean excerpt**

```lean
theorem coverage_iff (hX : IsFairWalk P X) (f : ℕ → ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∀ᵐ ω ∂P, (∀ᶠ n : ℕ in atTop, (1 - x) * n ≤ H (path X ω) (f n) n) ↔ CoverageTest f x
```

Further results support the definitions and the proof.

- `rho_isLeast` shows that the minimum defining $`\rho(x)`$ is attained, `rho_pos` that $`0\lt\rho(x)\lt1`$, and `existsUnique_B_eq_one` that $`B(\beta)=1`$ has a unique positive root $`\beta`$. By `exists_beta`, $`B(s)\lt1`$ for $`s>0`$ exactly when $`s\lt\beta`$. `isFairWalk_W` shows that fair walks exist, so the hypothesis of the main theorems can be satisfied.
- `one_time` is display (7). For $`x`$ in a compact subinterval of $`(0,1)`$ there are positive constants $`c,C,K`$ with the following bounds whenever $`k\ge1`$ and $`n\ge Kk^4`$.

```math
c\,w_k(x)\le\Pr\{R_k(n)>xn\}\le C\,w_k(x)
```

  This range of ranks contains $`1\le k\le C_0(\log n)^2`$ for all large $`n`$.
- `rate_sub` bounds the increments of $`I`$ on a compact subinterval of $`(0,1)`$ above and below by positive multiples of the increment of $`x`$. `exists_rate_lt` shows that $`I`$ takes arbitrarily small values.

## How the proof differs from the written one

The Lean proof works with the walk directly and uses no Brownian motion. The following steps of the written proof are replaced, not formalized.

- The one-time estimate comes from the exact law of the first return and a comparison with independent points, in place of the Pitman–Yor representation in displays (4) and (5), the Berry–Esseen theorem and the embedding estimate (8).
- The derivative formula (6) for $`I`$ is not stated. `rate_sub` supplies the bounds used in the proof.
- The cutoff on the ranks is a fixed power of $`n`$, in place of $`(\log n)^2`$.
- Probability one in the divergent case comes from restarting the walk at a zero and approximating events by events that depend on finitely many steps, in place of the Hewitt–Savage zero-one law.

The restart inequality (10) is proved in [the file on paths](../../lean/Conjectures/ExcursionCoverage/Paths.lean), and the two-time bounds (11) and (12) in [the file on distant times](../../lean/Conjectures/ExcursionCoverage/TwoTimes.lean) and [the file on nearby times](../../lean/Conjectures/ExcursionCoverage/Near.lean). The second moment argument (13) is in [this file](../../lean/Conjectures/ExcursionCoverage/Positive.lean).

The comparisons with earlier literature in the written proof and the review, and the example in the review of a sparse sequence with the same block minima, are not part of the formalization.

## Checks

The modules contain no `sorry` and declare no axioms. The theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`. To rebuild them, run `lake build Conjectures.ExcursionCoverage` in the `lean` directory.
