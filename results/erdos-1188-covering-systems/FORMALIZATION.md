# Lean formalization of the sharp constants for minimal distinct covering systems

The final statement is `Erdos1188MartinsUpperBound.limits`. It proves, with no hypothesis, the two limits asked for in [Pedro Martins's Question 6.7](https://zenodo.org/records/23427851):
```math
\lim_{x\to\infty}\frac{\log F(x)}{x\log x}=\lim_{x\to\infty}\frac{k(x)}{x}=1-\log 2.
```
The proof is split between two modules. [`Erdos1188CoveringSystems`](../../lean/Conjectures/Erdos1188CoveringSystems.lean) proves the lower bounds by the construction of Sections 2 to 6. Its `main_theorem` derives both limits from one hypothesis, `MartinsUpper`, which states Martins's published upper bounds (his Theorems 1.1 and 1.7). [`Erdos1188MartinsUpperBound`](../../lean/Conjectures/Erdos1188MartinsUpperBound.lean) proves `MartinsUpper` by the argument of Section 1 (`martinsUpper`) and applies `main_theorem`. It also proves the first consequence in Section 7 and, from the second, only the upper bound for $`\log_2 H(x)`$.

**Lean excerpt**
```lean
theorem limits :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) ∧
      Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2))
```

`tendsto_log_F` and `tendsto_k` state the two limits separately.

## Definitions

A system with distinct moduli in $`[2,x]`$ is a function `Sys x` that assigns to each modulus $`m`$ with $`2\le m\le x`$ either no class or a residue in `ZMod m`. It is a covering system when every integer lies in one of its classes. It is minimal when every class contains an integer that lies in no other class of the system. The theorem `isMinimal_iff_deletion` shows that, for covering systems, this is the same as minimality under deleting classes. `F x` is the number of minimal covering systems, counted with their residues, and `k x` is the largest number of classes among them. Both are defined in [Basic.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Basic.lean). Here $`x`$ is a natural number. For real $`x`$ one has $`F(x)=F(\lfloor x\rfloor)`$ and $`k(x)=k(\lfloor x\rfloor)`$, so the limits over real $`x`$ follow, but this step is not stated in Lean.

The second module adds `usedModuli S`, the set of moduli of the classes of $`S`$, and `eligible x`, the set of integers in $`[2,x]`$ all of whose prime factors $`p`$ satisfy $`p^2\le x`$. These are the $`\sqrt x`$-smooth integers of the written proof. Below, $`E(x)`$ is their number, and every sum over $`p`$ runs over primes.

## Lower bounds

- `Data.lower_bounds` in [Construction.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Construction.lean) gives the explicit construction. From selector primes, rough primes, binary rows with the distinguishing property, groups of moduli and a set of auxiliary divisors, it builds, for every choice of one bijection per group, a minimal covering system. It proves $`(M!)^G\le F(x)`$ and $`GM\le k(x)`$, where $`M=2^{bJ}`$ is the number of words. The local-to-global step through the Chinese remainder theorem, the enforcement classes for the smooth part, the auxiliary classes, the private integers and the injectivity of the encoding are all proved.
- `build` in [Build.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Build.lean) chooses these data when $`x\ge 1`$, $`h\ge 100`$, $`h^2\le u`$, $`u=\lfloor\log_2 x\rfloor/(2h^2)`$ (integer division) and there are enough squarefree divisors, the inequality that `hdiv_of_le` proves. It uses the averaging argument over binary rows (`exists_good_rows`, in [Combinatorics.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Combinatorics.lean)) and the grouping lemma. It takes $`J=h-2`$ and $`b=2hu`$, so that $`M=2^{2hu(h-2)}`$. It bounds the number of elements of `E0 h u x`, the integers that the construction can use, by $`GM`$ plus at most $`Gx/2^{8hu}+M+x/2^{\sigma}+(h-1)x/2^{2hu}`$, where $`\sigma=\lfloor(2hu-2h^3)/(h-2)\rfloor`$.
- `card_E0_ge` in [Count.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Count.lean) bounds the number of elements of `E0 h u x` from below. These are the integers $`n\le x`$ with $`n\ge 2^{2h^2u-hu}`$, all prime factors at most $`Z=2^{h^2u-10hu}`$, no square factor $`p^2`$ with $`p\gt 2^{2u}`$, $`2^{2u}`$-smooth part at most $`2^{hu}`$ and a prime factor above $`2^{8hu}`$. For $`h\ge 100`$, $`u\ge 1`$, $`x\ge 2^{2h^2u}`$ and every constant $`C`$ for which the smooth-part estimate below holds, their number is at least
```math
x-x\sum_{Z\lt p\le x}\frac1p-\frac{x}{2^{hu}}-\frac{x}{2^{2u}}-\frac{10Cx}{h}.
```
- `hdiv_of_le` in [Analytic.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Analytic.lean) derives the needed supply of squarefree divisors for $`h\ge 100`$ and $`u\ge 8h^4`$ from Mathlib's Chebyshev bound `Chebyshev.pi_ge`.
- `smoothPartBound` and `mertens_tail_proved` in [Mertens.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Mertens.lean) prove the two analytic estimates. `smoothPartBound` gives a constant $`C\ge 0`$ (the proof takes $`C=6`$) such that $`\sum_{1\le n\le x}\log s_v(n)\le Cx\log v`$ for all $`x`$ and all $`v\ge 2`$, where $`s_v(n)`$ is the largest divisor of $`n`$ whose prime factors are all at most $`v`$. `mertens_tail_proved` states that for every $`\eta\gt 0`$ there is $`T`$ with $`\sum_{Z\lt p\le x}1/p\le\log\log x-\log\log Z+\eta`$ whenever $`T\le Z\le x`$. The proofs use Legendre's formula, $`x!\le x^x`$, $`x^x/x!\le e^x`$ and Mathlib's bound `primorial_le_four_pow` to get Mertens's first theorem in the form $`\log n-3\le\sum_{p\le n}\log p/p\le\log n+\log 4`$ for $`n\ge 1`$ (`Sm_ge`, `Sm_le`), followed by discrete partial summation (`tail_partial`, `tail_bound`).
- `main_bound` in [Main.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Main.lean) combines these results at a single $`x`$, and `lower_bound` takes the limit. `lower_bound` has no hypotheses. It states that for every $`\varepsilon\gt 0`$, eventually $`k(x)\ge(1-\log 2-\varepsilon)x`$ and $`\log F(x)\ge(1-\log 2-\varepsilon)x\log x`$. `main_theorem` combines it with the hypothesis `MartinsUpper`.

## Upper bounds

- `prime_le_card_multiples_of_hasPrivate` is Martins's counting fact. Let $`S`$ be a covering system, let $`a_0 \bmod m_0`$ be a residue class with a private integer $`z`$ in $`S`$, and let $`p`$ be a prime factor of $`m_0`$. Then at least $`p`$ moduli of $`S`$ are multiples of $`p`$. Following Section 1, the proof keeps the residue of $`z`$ modulo every integer up to $`x`$ that is coprime to $`p`$ and varies its residue modulo $`p`$: it uses the integers $`z+Lj`$ for $`0\le j\lt p`$, where $`L`$ is the largest divisor of $`x!`$ that is coprime to $`p`$. For a minimal covering system, `prime_le_card_multiples` and `prime_sq_le` state that if a prime $`p`$ divides one of the moduli, then at least $`p`$ of the moduli are multiples of $`p`$, and so $`p^2\le x`$.
- Hence the moduli of a minimal covering system are eligible (`usedModuli_subset_eligible`). Such a system has at most $`E(x)`$ classes (`numClasses_le`), so $`k(x)\le E(x)`$ (`k_le_card_eligible`). Each eligible modulus $`n`$ is unused or has one of $`n`$ residues, so $`F(x)\le\prod_n(n+1)\le(x+1)^{E(x)}`$ (`F_le_prod`, `F_le_pow`).
- `card_eligible_add_sum_le` states $`E(x)+\sum_{\sqrt x\lt p\le x}\lfloor x/p\rfloor\le x`$, since an integer up to $`x`$ is a multiple of at most one prime above $`\sqrt x`$, and such multiples are not eligible.
- `tail_bound_lower` is the lower Mertens tail. For all integers $`2\le Z\le x`$,
```math
\sum_{Z\lt p\le x}\frac1p\ \ge\ \log\log(x+1)-\log\log(Z+1)-\frac{\log 4+3}{\log Z}.
```
It follows from `Sm_ge` and `Sm_le` by partial summation, and `sum_inv_prime_sqrt_ge` deduces $`\sum_{\sqrt x\lt p\le x}1/p\ge\log 2-(9\log 2+12)/\log x`$ for $`x\ge 4`$.
- `primeCounting_le` states $`\pi(x)\le(4\log 2+2)x/\log x`$ for $`x\ge 2`$. It follows from Mathlib's bound `Chebyshev.pi_le_log4_mul_div` and controls the rounding loss in $`\lfloor x/p\rfloor\ge x/p-1`$. With these, `card_eligible_le` proves $`E(x)\le(1-\log 2)x+24x/\log x`$ for $`x\ge 2`$.
- `k_le_explicit` and `log_F_le_explicit` give, for every integer $`x\ge 2`$,
```math
k(x)\le(1-\log 2)x+\frac{24x}{\log x},\qquad \log F(x)\le(1-\log 2)\,x\log x+25x.
```
`martinsUpper` deduces `MartinsUpper`, defined in [Main.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Main.lean): for every $`\varepsilon\gt 0`$, eventually $`k(x)\le(1-\log 2+\varepsilon)x`$ and $`\log F(x)\le(1-\log 2+\varepsilon)x\log x`$.

**Lean excerpt**
```lean
def MartinsUpper : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
    (k x : ℝ) ≤ (1 - Real.log 2 + ε) * x ∧
      Real.log (F x) ≤ (1 - Real.log 2 + ε) * (x * Real.log x)

theorem martinsUpper : Erdos1188CoveringSystems.MartinsUpper
```

## Section 7

- **Typical systems.** `numOmitting x t` is the number of minimal covering systems $`S`$ with at least $`t`$ eligible moduli outside `usedModuli S`. A weighted count gives the bound $`2^{E(x)}x^{E(x)-t}`$ for every real $`t`$ when $`x\ge 1`$ (`numOmitting_le`). `proportion_omitting_le` states that for every real $`\varepsilon`$ and every $`\delta\gt 0`$, for all large $`x`$, the proportion of the $`F(x)`$ systems that omit at least $`\varepsilon x`$ eligible moduli is at most
```math
\exp\big((-\varepsilon+\delta)\,x\log x\big).
```
`numOmitting_le_exp_mul_F` is the same bound multiplied out by $`F(x)`$. The statement has content only for $`\varepsilon\gt 0`$.
- **Sets of moduli.** `H x` is the number of different sets of moduli of the systems counted by `F x`. `H_le_two_pow` proves $`H(x)\le 2^{E(x)}`$, and `logb_H_le` gives, for every $`\delta\gt 0`$, $`\log_2 H(x)\le(1-\log 2+\delta)x`$ for all large $`x`$. This is only the upper half of the formula $`\log_2 H(x)=(1-\log 2+o(1))x`$.

## Scope

Both limits of the theorem are formalized with no hypothesis. The analytic inputs are elementary: Mertens's first theorem with explicit error terms, partial summation, and Chebyshev's bounds and Bertrand's postulate from Mathlib replace the Mertens and prime number theorem estimates cited in the written proof. Apart from the step from natural to real $`x`$ noted under Definitions, two parts of the written result are not formalized. The first is the rest of the second consequence in Section 7. For every $`\varepsilon\gt 0`$ and all large $`x`$, it gives a set $`V`$ of at least $`(1-\log 2-\varepsilon)x`$ moduli such that every subset of $`V`$ is the intersection of $`V`$ with the moduli of a minimal covering system whose other moduli all lie below $`\min V`$. Hence $`\log_2 H(x)\ge(1-\log 2-o(1))x`$. It needs a variant of the construction, with selector classes for the lexicographic cutoffs. The second is the finite example in `check.py`. Both modules use only the axioms `propext`, `Classical.choice` and `Quot.sound`. They have no `sorry` and no native computation.

The [JSP-000993 formalization](https://github.com/Drag0ndddd1118/jsp-000993-formalization), submitted as [pull request 5637](https://github.com/TheJustinSunPrize/awards/pull/5637) to the Justin Sun Prize awards repository, formalized the finite facts of Section 1 earlier: a prime dividing a modulus of a minimal covering system divides at least that many moduli (`JSP993.local_lemma`), its square is at most $`x`$ (`JSP993.moduli_sqrt_smooth`), and the resulting product bound for $`F(x)`$ (`JSP993.F_le_prod_smooth`). Its systems are finite sets of pairs, and its bound for $`\log F(x)`$ is $`x\log(x+1)`$. No code was taken from it, and that project was not rebuilt here. The finite facts were proved again here for `Sys x`.

[Lean source for the upper bounds](../../lean/Conjectures/Erdos1188MartinsUpperBound.lean) · [Lean source for the lower bounds](../../lean/Conjectures/Erdos1188CoveringSystems.lean)
