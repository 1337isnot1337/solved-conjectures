# Lean formalization of the high-dimensional ruler bound

The module `ErikssonHighDimensionalRulers` formalizes the main lower bound (1) of the [written proof](PROOF.md) with the exact constant $`7682400`$. It then derives [Eriksson's Conjecture 4.3](https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/versions/v1/) with the stated exponential error, assuming that the fixed-dimensional limit $`c_d`$ exists. The development is in one file and uses no `sorry`, no custom axioms and no `native_decide`. Each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/ErikssonHighDimensionalRulers.lean)

## Main theorems

`ErikssonHighDimensionalRulers.card_sq_lower_bound` is inequality (1). Let $`N\ge1`$ and let $`A`$ be a finite set of points of $`\mathbb R^d`$. Suppose that every integer vector $`v`$ with $`|v_j|\le N`$ for all $`j`$ is a difference $`x-y`$ of two points of $`A`$. Then

```math
|A|^2\ \ge\ \frac{(2N+1)^d}{1/2+\exp(-d/7682400)} .
```

**Lean excerpt**

```lean
theorem card_sq_lower_bound (d N : ℕ) (hN : 1 ≤ N) (A : Finset (Fin d → ℝ))
    (hA : ∀ v : Fin d → ℤ, (∀ j, |v j| ≤ N) →
      ∃ x ∈ A, ∃ y ∈ A, x - y = fun j => (v j : ℝ)) :
    ((2 * N + 1 : ℝ)) ^ d / (1 / 2 + Real.exp (-(d : ℝ) / 7682400)) ≤ (A.card : ℝ) ^ 2
```

`card_sq_lower_bound_int` states the same bound for finite $`A\subset\mathbb Z^d`$, the setting of the source.

The ruler problem uses `IsRuler d N A`: $`A\subseteq\{0,\ldots,N\}^d`$ and $`A-A\supseteq\{-N,\ldots,N\}^d`$. `F d N` is the least size of such a ruler, defined as `sInf` of the attained sizes; the full box shows that the set is nonempty. Unconditionally, `F_lower_normalised` gives for every $`N\ge1`$

```math
\frac{F_d(N)}{N^{d/2}}\ \ge\ 2^{d/2}\sqrt2\,\bigl(1-\exp(-d/7682400)\bigr),
```

and `F_upper` gives, for every $`\delta>0`$ and all sufficiently large $`N`$,

```math
\frac{F_d(N)}{N^{d/2}}\ \le\ 2^{(d+1)/2}+\delta .
```

`F_lower_normalised_sharp` gives the sharper lower factor of (3): for every $`N\ge1`$

```math
\frac{F_d(N)}{N^{d/2}}\ \ge\ 2^{d/2}\,\frac{\sqrt2}{\sqrt{1+2\exp(-d/7682400)}} .
```

These are the liminf and limsup forms of (3). Only the lower bounds hold for every $`N\ge1`$; the upper bound is asymptotic. The real-marks theorem `card_sq_lower_bound` covers marks anywhere in $`\mathbb R^d`$, but only for the lower bound.

`eriksson_conjecture_4_3_of_limits_exist` combines them. It is **conditional on the existence of $`c_d`$**: it is not a Lean verification of Conjecture 4.3 on its own. If $`F_d(N)/N^{d/2}`$ converges to $`c_d`$ for every $`d`$, then for every $`d`$

```math
0\ \le\ \sqrt2-\frac{c_d}{2^{d/2}}\ \le\ \sqrt2\,\exp(-d/7682400),
```

and $`c_d/2^{d/2}\to\sqrt2`$. Under the same hypothesis, `c_lower_sharp_of_limits_exist` gives $`c_d/2^{d/2}\ge\sqrt2/\sqrt{1+2\exp(-d/7682400)}`$.

**Lean excerpt**

```lean
theorem eriksson_conjecture_4_3_of_limits_exist (c : ℕ → ℝ)
    (hc : ∀ d : ℕ, Tendsto (fun N : ℕ => (F d N : ℝ) / Real.sqrt N ^ d) atTop (𝓝 (c d))) :
    (∀ d : ℕ, 0 ≤ Real.sqrt 2 - c d / Real.sqrt 2 ^ d ∧
      Real.sqrt 2 - c d / Real.sqrt 2 ^ d ≤ Real.sqrt 2 * Real.exp (-(d : ℝ) / 7682400)) ∧
    Tendsto (fun d : ℕ => c d / Real.sqrt 2 ^ d) atTop (𝓝 (Real.sqrt 2))
```

## How the proof is organized

1. **Pinsker's inequality.** `key_ineq` proves $`3(x-1)^2\le(2x+4)(x\log x-x+1)`$ for $`x\ge0`$ by two monotonicity arguments. With the Sedrakyan form of Cauchy–Schwarz it gives `pinsker`, inequality (8), for finitely supported laws tested against any complex function of modulus at most one.
2. **Entropy of uniform laws on cells.** For a finite cell $`C`$ and a function $`F`$, `cnt C F ω` counts the points of $`C`$ where $`F`$ takes the value $`F(\omega)`$. Entropy, mutual information (`mi`), total correlation (`tc`) and relative entropy from the uniform law on $`B_N`$ (`Dce`) are sums over $`C`$ of logarithms of these counts. `gibbs`, `ent_le`, `subadd` and `mi_ge` give Gibbs' inequality, the bound by the logarithm of the number of values, subadditivity over coordinates and Pinsker's inequality for mutual information.
3. **Revealing one bit (Section 2.1).** `sign_select` chooses a $`\pm1`$ function of one vertex that keeps half the covariance. It takes the sign of the real or imaginary part of a fibre sum, a finite replacement for the uniform threshold of the written proof with the same factor $`1/2`$. `bit_exists` gives mutual information at least $`b^2/8`$. `drop_ge` shows that the conditional total correlation drops by at least this amount, with the two cancelling terms of the written proof. `step`, `iterate` and `exists_good` run the increment with transcripts stored as lists of bits. The number of revealed bits is at most $`3200L`$, where $`3200=128/a^2`$ and $`a=1/5`$.
4. **Charging the differences (Section 2.2).** `phase` is the three-number obstruction (4). `char_sum`, `char_mean` and `aN_ge` give (5): the mean of $`e^{i\theta y}`$ over $`B_N`$ at $`\theta=3\pi/(2N+1)`$ is $`-a_N`$ with $`a_N\ge1/5`$, using $`\sin x\le x`$ and $`\pi\lt3.15`$. `cell_charge`, `j_charge` and `edge_upper` give (10) and the bound by $`L`$ plus the transcript entropy. `triangle_bound` concludes that a set of triangles $`\Omega`$ satisfying the hypotheses of Section 3 has $`|\Omega|\le|A|^3e^{-d/7682400}`$. In the written notation this is $`p\le e^{-d/7682400}`$.
5. **One edge for each difference (Section 3).** `exists_rep` chooses a symmetric relation with exactly one ordered pair for each difference in $`B_N^d`$ and one loop. `triangles_cnt` shows that each value of a cyclic difference is taken by at most $`|A|`$ triangles. `tri_lower` proves $`p\ge\beta(2\beta-1)`$ by counting common neighbours.
6. **Upper construction (Section 4).** `con_isRuler` and `con_card` verify the face-corner ruler $`(L\times(L\cup R)^{d-1})\cup P^d`$ and its size bound $`2^{d-1}h^d+(\lfloor N/h\rfloor+2)^d`$. `F_upper` chooses $`h=\lceil\kappa\sqrt N\rceil`$ with $`\kappa^d=2^{-(d-1)/2}`$.

In two places the Lean argument takes a slightly different route with the same constants. The transcript entropy is bounded by the logarithm of the number of cells. For the differences, each value has at most $`|A|`$ triangles in the whole set, so the cell-wise entropy is bounded below directly; the written proof uses $`I(Y;Z)\le H(Z)`$ instead.

## Scope

- **Not formalized: the existence of $`c_d`$ (Section 5).** The primitive-root lifting argument uses the prime number theorem, which this module does not formalize. `eriksson_conjecture_4_3_of_limits_exist` and `c_lower_sharp_of_limits_exist` take the existence of every limit as the explicit hypothesis `hc`. The unconditional theorems `F_lower_normalised`, `F_lower_normalised_sharp` and `F_upper` give the same bounds for the liminf and limsup.
- **Not formalized: the [strict planar inequality](PLANAR.md) and the [supplementary lower bound on the gap](gap.md).** The latter relies on the continuous transfer theorem in Eriksson's preprint.
- Lean status: partial. Conjecture 4.3 is formalized only conditionally on the existence of every $`c_d`$, so a catalogue entry must not mark it as fully Lean verified.
- The lower bound (1) is fully formalized for every $`d\ge0`$ and $`N\ge1`$, for real and for integer marks, with no restriction on the location of the marks.

## Checking

```text
cd lean && lake build Conjectures.ErikssonHighDimensionalRulers
```

On the pinned toolchain (Lean 4.35.0, Mathlib v4.35.0) the build succeeds. The axiom check prints `[propext, Classical.choice, Quot.sound]` for `card_sq_lower_bound`, `card_sq_lower_bound_int`, `triangle_bound`, `F_lower_normalised`, `F_lower_normalised_sharp`, `F_upper`, `eriksson_conjecture_4_3_of_limits_exist` and `c_lower_sharp_of_limits_exist`.
