# Lean formalization of the planar short-window counts

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the partial Lean formalization in [#4015](https://github.com/1337isnot1337/solved-conjectures/pull/4015) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [original argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/PROOF.md).

The Lean development proves the theorems of the written proof, their endpoint variants and the limits stated in the result's README, assuming one published theorem as an explicit hypothesis: the cover-time theorem of Dembo, Peres, Rosen and Zeitouni. Theorem 3, equation (2), the exponential limit of the local time and the range law do not use it. The results that do use it are conditional in Lean, so the verification is partial.

[Main Lean file](../../lean/Conjectures/PlanarShortWindows.lean)

## The model

- `Steps` is the space of sequences of steps and `W` is the product law under which each step is one of the four unit vectors with probability 1/4. `Pr A` is the `W`-probability of `A` as a real number, and `pos ω n` is the position after $`n`$ steps from the origin.
- `F n m ω` is the number of sites at times $`n+1,\ldots,n+m`$ that do not occur at times $`0,\ldots,n`$. The lemma `F_times` shows that this is the number of discovery times.
- `R n m ω` is the number of distinct sites at times $`n,\ldots,n+m`$, and `loc n ω` is the number of visits to $`S_n`$ through time $`n`$. `En' n ω` is $`\pi\ell_n/\log n`$.
- `Win l n m` says that $`n`$ and $`m`$ tend to infinity and $`\log m/\log n\to0`$ along the filter `l`. The index type is arbitrary. `win_exists` gives an example with $`n=2^{k^2}`$ and $`m=2^k`$. Most statements ask that the filter be countably generated, which includes all sequences.
- `expMeasure 1` and `gaussianReal 0 1` are Mathlib's exponential law of mean one and standard normal law. `TendstoInDistribution` is Mathlib's convergence in law.

## The assumed theorem

`DPRZ` is Theorem 1.4 of A. Dembo, Y. Peres, J. Rosen and O. Zeitouni, *Cover times for Brownian motion and random walks in two dimensions*, Annals of Mathematics 160 (2004), <https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=4>. For every $`v\gt0`$, the probability that the walk covers the disk of radius $`w`$ about the origin by a time $`k`$ with $`\log k\le v(\log w)^2`$ tends to $`e^{-4/v}`$ as $`w\to\infty`$ through the integers.

**Lean excerpt**

```lean
def DPRZ : Prop := ∀ v : ℝ, 0 < v →
  Tendsto (fun w : ℕ => Pr {ω | ∃ k : ℕ, (∀ y, nm y ≤ w → ∃ j ≤ k, pos ω j = y) ∧
    Real.log k ≤ v * Real.log w ^ 2}) atTop (𝓝 (Real.exp (-4 / v)))
```

The other cited results are proved in the development. These are the expansion of the planar potential kernel, the Dvoretzky–Erdős range law with its moment bounds, and the exponential law of the local time. For the kernel the development proves an error term of order $`1/|x|`$. This is weaker than the cited order $`|x|^{-2}`$ and is enough for every step.

## Main theorems

All names are in the namespace `PlanarShortWindows`. Write $`H=\log n`$ and $`L=\log m`$.

- `theorem_one` is Theorem 1 for one window. It contains the law of $`E_n`$, equation (1), the limit of the probability of no discovery when $`L^2/H\to0`$, the agreement of the events $`F=0`$ and $`E_n\gt a`$ when $`L^2/H\to a`$ with $`0\lt a\lt\infty`$, and both assertions of (2) when $`L^2/H\to\infty`$.
- `discovery_free` is the first assertion of (2), that a discovery occurs with probability tending to one, proved without `DPRZ`. `ratio_law` is the second one.
- `size_law_list`, `no_discovery_list`, `critical_zero_list`, `discovery_free_list` and `ratio_law_list` give these comparisons simultaneously for a finite family of windows at the same $`n`$.
- `theorem_one_curve` is equation (3) with the supremum over a compact interval of positive $`u`$, together with convergence in law of the whole curve. The second part says that expectations of bounded continuous functionals converge in the uniform metric on functions on the interval. The limit is the curve $`u\mapsto(u-E/u)_+`$.
- `theorem_two` is Theorem 2. It contains (10) uniformly over real $`t\ge t_0`$, (11), the uniform limit of $`\log F/L`$ given $`F\gt0`$ when $`L^2/H\to0`$, and both moment asymptotics in (12) for every real $`p\gt0`$. The conditional limit is stated through the distribution function at every real argument.
- `theorem_three` is Theorem 3. It contains (18) and the density $`e^{-|x|}/2`$ of the second marginal. It does not assume `DPRZ`. The limit is given as the law of $`(E,\sqrt{2E}\,Z)`$ on a product space, so the conditional normal law with variance $`2E`$ is visible in the statement.

The form of (10) in `theorem_two` is as follows.

**Lean excerpt**

```lean
∀ t₀ : ℝ, 0 < t₀ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t : ℝ, t₀ ≤ t →
  |Pr {ω | Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} /
    (1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i)))) - 1| ≤ ε
```

## Statements of the README

These are in the [corollaries file](../../lean/Conjectures/PlanarShortWindows/Corollaries.lean). `win n u` is $`\lfloor\exp(u\sqrt{\log n})\rfloor`$.

- `zero_critical` says that the probability of no discovery at $`u=1`$ tends to $`e^{-1}`$.
- `many_critical` says that the probability of more than $`\sqrt m`$ discoveries at $`u=1`$ tends to $`1-e^{-1/2}`$.
- `exponent_law` says that $`\log(1+F)/\log m`$ tends in law to $`(1-E/u^2)_+`$ for each fixed $`u\gt0`$, and `exponent_cdf` gives the limiting distribution function at positive arguments.

## Endpoint conventions

These are in the [endpoint file](../../lean/Conjectures/PlanarShortWindows/Endpoint.lean). `Fi n m ω` is $`F+I_n`$, where $`I_n=1`$ when $`S_n`$ is new at time $`n`$. The lemma `Fi_times` identifies it with the number of discovery times from $`n`$ through $`n+m`$.

- `size_law_incl`, `no_discovery_incl`, `critical_zero_incl`, `discovery_incl`, `discovery_free_incl`, `ratio_law_incl`, `curve_law_incl` and `curve_limit_incl` are the versions of Theorem 1.
- `tail_law_incl`, `positive_law_incl`, `uniform_law_incl`, `frac_moment_incl` and `count_moment_incl` are the versions of Theorem 2.
- `fluctuations_incl` is the version of (18).
- `bb_ratio` proves that the probability of $`I_n=1`$ is $`o(L/H)`$.
- `R_sub_one` shows that the window after time $`n`$ has $`R-1`$ sites other than $`S_n`$.
- `F_open` and `Win.pred` treat an excluded right endpoint by passing to the window of length one less.

## Steps of the proof

Most numbered estimates of the proof have their own lemmas in the [module folder](../../lean/Conjectures/PlanarShortWindows). For (6) only the upper bound `cover_up` is stated, which is all the argument needs. Among the others are `uncovered` for (7), `cond_tail` and `cond_tail_time` for (16) at the exit from a disk and at time $`n`$, `sharp` for (17) and `joint_time` for (18) on two independent walks. Some arguments are organized differently. In (10) the passage to subsequences is replaced by ultrafilters, and the moments come from a layer-cake integral with dominated convergence.

## Not covered

The comparison with earlier work and the additional remarks in the review file are not numbered results of the proof and are not formalized. The theorem of Dembo, Peres, Rosen and Zeitouni is assumed, not proved.
