# Lean formalization of the factorial excess package

**Status: partial.** The module `Erdos400FactorialExcess` proves the exact arithmetic, the finite lemmas and the elementary deductions of this package. It does not prove the asymptotic main theorems: the [two-factor theorem](two-factors/README.md) and the two parts of the [general lower bounds](general.md). Those statements appear only as named propositions in the premises of proved implications. No published theorem or claim of the note is assumed as a hypothesis of an unconditional result, and the development introduces no axiom. Every theorem listed below depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source (root module)](../../lean/Conjectures/Erdos400FactorialExcess.lean) · [component files](../../lean/Conjectures/Erdos400FactorialExcess/)

## What the definitions model

`Erdos400FactorialExcess.Admissible k n a` says that `a : Fin k → ℕ` has positive entries and that $`\prod_i a_i!`$ divides $`n!`$. `Erdos400FactorialExcess.g k n : ℕ` is the supremum of the natural numbers $`e`$ with $`\sum_i a_i=n+e`$ for an admissible tuple. `isGreatest_g` shows that for $`k\ge1`$ this value is attained and is the greatest integer excess $`a_1+\cdots+a_k-n`$, so it is the function $`g_k(n)`$ of the [problem statement](README.md). `isGreatest_g_zero_convention` proves that allowing zero arguments gives the same maximum, as stated in [the source notes](SOURCES.md).

`level h P a T` is the integer $`\lceil (h(a\bmod P)-(T\bmod P))/P\rceil`$, the number of carry units at modulus $`P`$. `f h s r` is the score $`f_s(r)=\lceil hr-s\rceil/h`$ of Section 1 of the general note. `C0` is $`3/\log 12`$, `ω` is $`2C_0\log2-1`$, `τ p` is $`\log_2 p/(p-1)`$ and `score p` is the per-position score $`a_p`$ of (2) in the two-factor proof.

## Main theorems

### The function and the pointwise upper bound for two factors

**Lean excerpt**

```lean
theorem isGreatest_g {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    IsGreatest {z : ℤ | ∃ a : Fin k → ℕ, Admissible k n a ∧ z = (∑ i, (a i : ℤ)) - n}
      (g k n : ℤ)

theorem pred_le_g {k n : ℕ} (hn : 1 ≤ n) : k - 1 ≤ g k n

theorem g_two_le (n : ℕ) (hn : 1 ≤ n) :
    g 2 n ≤ Nat.log 2 n + Nat.log 2 (2 * Nat.log 2 n + 4) + 2

theorem eventually_g_two_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ n, 1 ≤ n → n ≤ x → (g 2 n : ℝ) ≤ (1 + ε) * Real.logb 2 x
```

- `pred_le_g`: for $`n\ge1`$, $`g_k(n)\ge k-1\ge0`$, from the tuple of $`n`$ and $`k-1`$ ones.
- `g_two_le` is an explicit form of $`g_2(n)\le\log_2 n+O(\log\log n)`$ from Section 1 of the two-factor proof. The proof follows the note: $`m!`$ divides $`\binom{a+b}{a}`$, so $`m-s_2(m)=\nu_2(m!)\le\log_2(a+b)\le\log_2 n+1`$. Here $`s_2`$ is the binary digit sum, with $`s_2(m)\le\log_2 m+1`$. The supporting lemma is `excess_le_log`.
- `eventually_g_two_le` is the upper half of the two-factor typical law, in a stronger pointwise form. For every $`\varepsilon\gt0`$ and all large $`x`$, every $`1\le n\le x`$ has $`g_2(n)\le(1+\varepsilon)\log_2 x`$.

### Reductions of the two-factor theorem

**Lean excerpt**

```lean
def TwoFactorTypicalLaw : Prop :=
  ∀ ε > 0, Tendsto (fun x : ℕ =>
    ((#{n ∈ Icc 1 x | ε * Real.logb 2 x < |(g 2 n : ℝ) - Real.logb 2 x|} : ℕ) : ℝ) / x)
    atTop (𝓝 0)

def TwoFactorAverageLaw : Prop :=
  Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x, (g 2 n : ℝ)) / (x * Real.logb 2 x)) atTop (𝓝 1)

theorem averageLaw_of_typicalLaw (hT : TwoFactorTypicalLaw) : TwoFactorAverageLaw

def TwoFactorLowerHalf : Prop :=
  ∀ ε > 0, Tendsto (fun x : ℕ =>
    ((#{n ∈ Icc 1 x | (g 2 n : ℝ) < (1 - ε) * Real.logb 2 x} : ℕ) : ℝ) / x) atTop (𝓝 0)

theorem typicalLaw_of_lowerHalf (hL : TwoFactorLowerHalf) :
    TwoFactorTypicalLaw ∧ TwoFactorAverageLaw
```

- `TwoFactorTypicalLaw` and `TwoFactorAverageLaw` are the two displayed assertions of the two-factor theorem, with $`n`$ over the positive integers up to $`x`$.
- `averageLaw_of_typicalLaw` is Section 7 of the two-factor proof and item 8 of [the self-review](REVIEW.md). The typical law implies the summatory asymptotic, by the uniform logarithmic upper bound and $`g_2\ge0`$.
- `typicalLaw_of_lowerHalf` shows that the whole two-factor theorem follows from its lower half. The lower half, `TwoFactorLowerHalf`, is the computer-assisted part and is **not** proved in Lean.

### Legendre's formula in carry form and the digit budget

**Lean excerpt**

```lean
theorem factorization_quotient {p h a T B : ℕ} (hp : p.Prime) (hh : 1 ≤ h) (hT : h * a ≤ T)
    (hB : Nat.log p T < B) :
    (((T ! / ((a !) ^ h * (T - h * a)!)).factorization p : ℕ) : ℤ) =
      ∑ j ∈ Ico 1 B, level h (p ^ j) a T

theorem factorization_choose_eq_card {p a T B : ℕ} (hp : p.Prime) (haT : a ≤ T)
    (hB : Nat.log p T < B) :
    (T.choose a).factorization p = #{j ∈ Ico 1 B | T % p ^ j < a % p ^ j}

theorem dvd_iff_digit_budget (h a b n m : ℕ) (hsum : h * a + b = n + m) :
    (a !) ^ h * b ! ∣ n ! ↔
      ∀ p : ℕ, p.Prime → (p.digits n).sum + m ≤ h * (p.digits a).sum + (p.digits b).sum
```

- `factorization_quotient` is the display of Section 1 of [the general note](general.md). With `level_eq` it gives $`\lfloor T/P\rfloor-h\lfloor a/P\rfloor-\lfloor b/P\rfloor=\lceil(h(a\bmod P)-(T\bmod P))/P\rceil`$ at each $`P=p^j`$.
- `factorization_choose_eq_card` is the Kummer form used in Section 1 of the two-factor proof. The valuation of $`\binom{T}{a}`$ counts the levels with $`a\bmod p^j\gt T\bmod p^j`$. This is the carry orientation of item 1 of the self-review.
- `dvd_iff_digit_budget` is condition (1) of the general note in digit-sum form, with `digit_budget` the signed identity $`(p-1)(\nu_p(n!)-\nu_p((a!)^hb!))=hs_p(a)+s_p(b)-s_p(n)-m`$. This is the identity tested by `check_demand` in [the checker](check.py).
- `ceil_fract_identity` is the identity $`f_s(r)+s/h=r+\{b/P\}/h`$ used before (1). `f_mono` and `f_mem_Icc` show that $`f_s`$ is nondecreasing with values in $`[0,1]`$. `ceil_decomp` is the decomposition behind (6): for $`0\le s\lt1`$ we have $`\lceil hr-s\rceil=\lfloor hr\rfloor+[s\lt\{hr\}]`$.
- `child_lower_score` is the pointwise lower score $`Z_p`$ of Section 3, the inequality tested by `check_interval`.

### Growing primes

**Lean excerpt**

```lean
theorem large_prime_demand {p h a n m : ℕ} (hp : p.Prime) (hmp : m < p) (hh : 1 ≤ h)
    (hT : h * a ≤ n + m) (ham : m ≤ a % p) :
    ((n + m)! / n !).factorization p ≤
      ((n + m)! / ((a !) ^ h * (n + m - h * a)!)).factorization p

theorem demand_le {p n m H : ℕ} (hp : p.Prime)
    (hH : ∀ i < m, ¬ p ^ (H + 1) ∣ n + 1 + i) :
    (p - 1) * ((n + m)! / n !).factorization p ≤ m + (p - 1) * H

theorem extra_carries {h P a T : ℕ} (hP : 0 < P) (hh : 2 ≤ h) (ha : 9 * P ≤ 10 * (a % P)) :
    (h : ℤ) ≤ 4 * level h P a T ∧ (10 * (T % P) < P → 4 + (h : ℤ) ≤ 4 * level h P a T)
```

- `large_prime_demand` is the last step of Section 5 of the general note and of Section 6 of the two-factor proof, for every $`h\ge1`$. For a prime $`p\gt m`$, the single condition $`a\bmod p\ge m`$ already gives $`\nu_p(T!/n!)\le\nu_p(T!/((a!)^hb!))`$.
- `demand_le` is the bound $`D_p\le m/(p-1)+H_p`$ of Section 5 of the general note, with $`H_p`$ given as a bound on the valuations of the new factors. Taking $`H`$ as in the two-factor proof gives (1) there.
- `extra_carries` is the level estimate of Section 5 of the general note for $`h\ge2`$, tested by `check_extra_carries`. A digit of $`a`$ at least $`0.9p^j`$ at level $`j`$ gives $`h/4`$ units. When $`T\bmod p^j\lt p^j/10`$ it gives $`1+h/4`$ units. `one_le_level` and `level_nonneg` give the unit from a strict comparison and nonnegativity.

### Consequences of the general lower bounds

**Lean excerpt**

```lean
def GeneralPart1 (h : ℕ) (δ : ℝ) : Prop :=
  ∃ C η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
    ((#{n ∈ Ico X (2 * X) | ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a !) ^ h * b ! ∣ n ! ∧
        h * a + b = n + ⌊(h : ℝ) * (C0 + δ) * Real.log X⌋₊} : ℕ) : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

theorem consequences_of_part1 {h : ℕ} (hh : 1 ≤ h) {δ : ℝ} (hδ : 0 < δ)
    (hP : GeneralPart1 h δ) :
    Tendsto (fun x : ℕ => ((#{n ∈ Icc 1 x |
        (g (h + 1) n : ℝ) < (h : ℝ) * (C0 + δ / 2) * Real.log n} : ℕ) : ℝ) / x) atTop (𝓝 0) ∧
      ∀ c' < (h : ℝ) * (C0 + δ),
        ∀ᶠ x : ℕ in atTop, c' * x * Real.log x ≤ ∑ n ∈ Icc 1 x, (g (h + 1) n : ℝ)

theorem pointwise_of_part2 {h : ℕ} {δ : ℝ} (hP : GeneralPart2 h δ) :
    ∀ᶠ n : ℕ in atTop, ⌊((h : ℝ) - 1) * (C0 + δ) * Real.log n⌋₊ ≤ g (h + 1) n
```

- `GeneralPart1 h δ` and `GeneralPart2 h δ` state Part 1 and Part 2 of the general lower bounds for a given $`h`$ and $`\delta`$. Part 2 is meant for $`h\ge2`$. Neither is proved.
- `consequences_of_part1` is the "Consequently" paragraph of the general note. For $`k=h+1`$ it gives $`g_k(n)\ge h(C_0+\delta/2)\log n`$ outside density zero, and $`\sum_{n\le x}g_k(n)\ge c'x\log x`$ for large $`x`$ and every $`c'\lt h(C_0+\delta)`$. The latter is the stated lower limit. The generic versions are `density_of_dyadic` and `mean_of_dyadic`. They use a dyadic covering, `card_filter_le_blocks`.
- `le_g_of_rep` turns repeated arguments $`(a,\ldots,a,b)`$ into a lower bound for $`g_{h+1}`$. `pointwise_of_part2` records Part 2 as a pointwise bound for $`g`$.

### Constants

**Lean excerpt**

```lean
theorem balance : (1 + ω) / (2 * Real.log 2) = C0 ∧ (2 - ω) / Real.log 3 = C0

theorem ω_mem : 0 < ω ∧ ω < 1

theorem two_div_log_five_le (p : ℕ) (hp : 5 ≤ p) :
    2 / Real.log 5 ≤ ((p : ℝ) - 1) / (2 * Real.log p) ∧ C0 < ((p : ℝ) - 1) / (2 * Real.log p)

theorem score_spec (p : ℕ) (hp : p.Prime) :
    τ p ≤ score p ∧ (p ≠ 2 → τ p < score p) ∧ (0.48 : ℝ) ≤ score p
```

- `balance`, `ω_mem`, `C0_lt_two_div_log_five` and `two_div_log_five_le` are the numerical facts of Section 4 of the general note. `all_targets_identity` and `unchosen_mean` are its two algebraic identities.
- `score_spec` is (2) of the two-factor proof. It includes (E1) of [the entropy note](two-factors/entropy.md) at 3 and 5 (`E1_three`, `E1_five`). These are proved from $`3^{10000}\lt2^{15854}`$ and $`5^{1000}\lt2^{2324}`$ by kernel computation. For $`p\ge7`$ the bound comes from $`p^{25}\lt2^{12(p-1)}`$. `mu_three`, `mu_five` and `carry_fixed_point` check the table means and the fixed point of the averaged carry recursion.
- `certificate_arithmetic`, `interpolation_remainder` and `cardinal_abs_sum_lt` check the decimal arithmetic around the interval certificate. They cover $`\beta_3+\beta_5=0.332\lt0.333\lt1/3`$, the residual allowance, the bound $`E\sum_{j\le16}8^j\lt10^{-10}`$ for $`E=16(\pi/2)^{32}/32!`$, and the Cauchy–Schwarz step $`\sum_i\lvert\ell_i\rvert\lt8`$ from $`\sum_i\ell_i^2\le63/32`$.

### Finite moment facts and the digit law

- `integral_ceil_sub`: $`\int_0^1\lceil y-s\rceil\,ds=y`$ for $`0\le y\le1`$ (Section 3 of the general note).
- `mean_decomp` and `variance_decomp`: mean $`(h+1)/2-s`$ and variance $`(h^2-1)/12+s(1-s)`$ of a uniform integer in $`\{0,\ldots,h-1\}`$ plus an independent Bernoulli variable of mean $`1-s`$. These are (5) and (6) after division by $`h`$ and $`h^2`$.
- `cov_nonneg_of_monotone`: two nondecreasing functions of one variable have nonnegative covariance under any finite uniform law.
- `tilt_density_spec`: the density $`1+(\mathop{\mathrm{sgn}}Y-\mathbb E\mathop{\mathrm{sgn}}Y)/2`$ lies in $`[0,2]`$ and has mean one. For centered $`Y`$ it gains exactly $`\mathbb E\lvert Y\rvert/2`$ (`check_moments`).
- `moment_interpolation_avg`: $`(\mathbb EY^2)^3\le(\mathbb E\lvert Y\rvert)^2\,\mathbb EY^4`$. This is the interpolation between the first and fourth moments.
- `abs_tilt_loss_le`: a density with $`\lvert d-1\rvert\le1`$ moves a mean by at most $`\sqrt{\mathbb EY^2}`$. This is the Cauchy–Schwarz loss for the other primes.
- `state_eq_one_iff`, `lt_append` and `card_state_one` are the digit law of the entropy note and the suffix remark of [the compression note](two-factors/compression.md). The recursion $`s_i=[x_i+s_{i+1}\gt d_i]`$ detects the strict suffix comparison. A strict comparison survives appended digits. Exactly $`p-1-d_i+b`$ digits give state one.

## Not covered

- **Two-factor theorem, lower half.** Not proved. This covers the block construction, the compression lemma, (T2), (T4), (T5), the equidistribution of the scale points and fractional parts, the bad-block estimate (4) and the martingale path selection. The Arb interval certificates (T3) and (E5), computed by [the verifier](two-factors/verify.py), stay outside Lean. Only the surrounding decimal arithmetic is checked. The matrix identity (E3), the derivative bound (E6), the discrete cosine orthogonality of the cardinal polynomials and the Fourier bounds (T1) are not formalized.
- **General lower bounds, Parts 1 and 2.** Not proved. This covers the concentration fact (2), the four-moment comparison lemma with its Fejér-kernel argument, the moment bounds (7), the random choice of bases and the martingale argument of Section 4. Section 5 is covered only for its exact arithmetic (`large_prime_demand`, `demand_le`, `extra_carries`). Its binomial-tail estimates and Branch's target sieve for $`h=1`$ are not formalized.
- **Dyadic passage in the two-factor proof.** The step from "outside $`o(X)`$ integers of $`[X,2X)`$" to "$`n\le x`$" is not formalized for the two-factor law. `TwoFactorLowerHalf` is stated directly on $`[1,x]`$.

[Lean source (root module)](../../lean/Conjectures/Erdos400FactorialExcess.lean)
