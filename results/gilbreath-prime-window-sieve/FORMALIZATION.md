# Lean formalization of the interior prime-window results

The module `GilbreathPrimeWindowSieve` formalizes both theorems of the [written proof](PROOF.md), its consequences, and the finite witness check reported in the [landing page](README.md). The two analytic theorems are proved from two cited published theorems, each stated as one explicit named hypothesis. The status is therefore **partial**: everything else, including the Mertens product estimate, the singular-series bound, the template count and the witness, is proved in Lean.

[Lean source](../../lean/Conjectures/GilbreathPrimeWindowSieve.lean) · [submodules](../../lean/Conjectures/GilbreathPrimeWindowSieve/)

## Model

`nthPrime i = Nat.nth Nat.Prime i` is 0-based, so `nthPrime 0 = 2` and the written condition $`i \ge 2`$ becomes `1 ≤ i` (odd primes only). `gap i` is the normalized gap $`(p_{i+1}-p_i)/2-1`$ as an integer, `absDiff f r j` is the depth-$`r`$ entry with leftmost input `f j` of the iterated absolute-difference triangle of `f`, and `arr = absDiff gap` is the array $`a_i^{(r)}`$. An entry `absDiff f r j` has right endpoint $`j+r`$.

A condition `Cond k` on a window of $`k`$ gaps fixes a depth, a right endpoint below $`k`$ and a target: a function from the list of gaps strictly preceding the right endpoint to a finite set of integers. This models the chronological targets of the proof. `startCount cs X` counts the starts `1 ≤ i` with `nthPrime i ≤ X` at which all conditions `cs j` hold.

## Cited theorems (hypotheses)

- `SelbergPrimeTupleUpperBound`: the Selberg upper-bound sieve for prime $`K`$-tuples, in the form that follows from Green–Tao, Proposition 3.1(i) and Lemma 4.1 (sieve level about $`X^{1/20}`$; for an inadmissible tuple both sides vanish for large $`X`$). For each $`K \ge 1`$ there are $`C, X_0`$ such that for $`X \ge X_0`$, distinct offsets $`0 \le b_j \le X`$ and every $`z \ge \Delta + K`$, the number of $`n`$ with $`\sqrt X \le n \le X`$ and all $`n+b_j`$ prime is at most $`C\,\mathfrak S_z(b)\,X/(\log X)^K`$. Here $`\mathfrak S_z`$ is the partial Euler product of the singular series over primes $`q \le z`$ and $`\Delta`$ is the product of the positive pairwise differences. Every later local factor lies in $`[0,1]`$, so this is equivalent to the usual bound by the full singular series.
- `BFTConsecutivePrimesInTuples`: Theorem 1 of Banks–Freiberg–Turnage-Butterbaugh (arXiv:1311.7003), with integer offsets, admissibility of the forms $`x+b_j`$, slope $`g`$ coprime to $`b_1\cdots b_k`$, and the conclusion that some $`m`$ of the forms are consecutive primes for infinitely many $`n \in \mathbb N`$.

## Main theorems

`sieve_bound hSel k`: for every number $`k`$ of gaps there are $`C, X_0`$, depending only on $`k`$, such that for all $`X \ge X_0`$, all $`2 \le H \le X`$, every $`s`$, all conditions `cs : Fin s → Cond k` with distinct right endpoints and all bounds $`T_j`$ on the target sizes (targets may depend on $`X`$ and on the earlier gaps),

```math
N(X) \le C\left(\frac XH + \sqrt X + \frac{X H^{k-s}}{(\log X)^{k+1}}\bigl(1+\log\log(3H)\bigr)^{k+1}\prod_{j} T_j\right).
```

**Lean excerpt**

```lean
theorem sieve_bound (hSel : SelbergPrimeTupleUpperBound) (k : ℕ) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℝ, 2 ≤ H → H ≤ X →
    ∀ (s : ℕ) (cs : Fin s → Cond k), Function.Injective (fun j => (cs j).endpoint) →
    ∀ T : Fin s → ℕ, (∀ j l, ((cs j).target l).card ≤ T j) →
      (startCount cs X : ℝ) ≤ C * (X / H + √X + X * H ^ (k - s) / Real.log X ^ (k + 1) *
        (1 + Real.log (Real.log (3 * H))) ^ (k + 1) * ∏ j, (T j : ℝ))
```

The proof steps are separate lemmas: `card_long_span_le` (long spans; Bertrand's postulate replaces the prime number theorem and gives the constant $`k\,2^{k+1}`$ in place of $`2k`$), `template_count` (the corner-fold count $`(M+1)^{k-s}\prod_j 2^{r_j}T_j`$ of gap templates) and `singular_series_bound` ($`0 \le \mathfrak S_z(b) \le C_K(1+\log\log(3H))^K`$ for distinct $`b_j \le H`$ and $`z \ge \Delta`$, using the proved Mertens bound `Erdos301Density.prod_inv_le`).

`block_fraction_bound hSel r w T`: for fixed depth $`r`$, length $`w`$ and size bound $`T`$ there are $`C \ge 0`$ and $`X_1`$ such that for $`X \ge X_1`$ and all target sets $`B_0,\dots,B_{w-1}`$ of at most $`T`$ integers (chosen after $`X`$), the number `blockCount r w Bs X` of starts with $`a^{(r)}_{i+l} \in B_l`$ for all $`l \lt w`$, divided by $`\pi(X)`$, is at most

```math
C\,(\log X)^{-w/(r+1)}\bigl(1+\log\log\log X\bigr)^{r+w+1}.
```

`two_valued_fraction_bound hSel r w hw`: for $`w \ge 2`$, the same holds for `twoValuedCount r w X`, the starts whose row block lies in $`\{0,d\}`$ for some integer $`d`$, with exponent $`(w-1)/(r+2)`$ in place of $`w/(r+1)`$. The Lean count allows every $`d`$, not only $`d \ge 2`$, so it contains the written one.

`typical_entry_large hSel r A`: for every depth $`r`$ and integer $`A`$, the number of `1 ≤ i` with $`p_i \le X`$ and $`a^{(r)}_i \le A`$, divided by $`\pi(X)`$, tends to $`0`$ as $`X \to \infty`$.

`lacunary_windows hBFT m q A hm hq`: for every $`m \ge 2`$, $`q \ge 1`$ and integer $`A`$ there are arbitrarily large starts $`i \ge 1`$ such that, in the normalized gap triangle of the $`m+1`$ consecutive odd primes $`p_i,\dots,p_{i+m}`$, every entry is at least $`A`$, every positive-depth entry is divisible by $`q`$, and every positive-depth absolute difference equals right parent minus left parent.

**Lean excerpt**

```lean
theorem lacunary_windows (hBFT : BFTConsecutivePrimesInTuples) (m q : ℕ) (A : ℤ)
    (hm : 2 ≤ m) (hq : 1 ≤ q) :
    ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ 1 ≤ i ∧
      (∀ r j, r + j < m → A ≤ arr r (i + j)) ∧
      (∀ r j, 1 ≤ r → r + j < m → (q : ℤ) ∣ arr r (i + j)) ∧
      (∀ r j, r + 1 + j < m → arr (r + 1) (i + j) = arr r (i + j + 1) - arr r (i + j))
```

`infinite_large_divisible_entries hBFT r q A hr hq`: for every depth $`r\ge1`$, $`q\ge1`$ and integer $`A`$, infinitely many entries at depth $`r`$ are at least $`A`$ and divisible by $`q`$.

## Finite witness

`readme_witness` is unconditional. The primes of the interval from 1693182318736717 to 1693182318771707 are certified by Lucas certificates (`run_sound`, from Mathlib's `lucas_primality`), every other integer there has a certified divisor (`scan_sound`), and the iterated differences are computed by `diffsIter` with a checkpoint row every 100 rows. All of these are kernel evaluations (`decide +kernel`) of checkers proved sound in `WitnessCheck`; the data is split over `WitnessData1` to `WitnessData5` and `WitnessTriangle1`, `WitnessTriangle2`.

**Lean excerpt**

```lean
theorem readme_witness :
    ∃ i : ℕ, 1 ≤ i ∧ nthPrime i = 1693182318736717 ∧ nthPrime (i + 968) = 1693182318771707 ∧
      absDiff (fun t => (nthPrime (i + t) : ℤ)) 968 0 = 4 ∧ arr 967 i = 2
```

The depth-968 entry of the raw prime triangle (depth 0 is the primes) is 4; `rawDiff_eq_two_mul_arr` converts it into the normalized value $`a^{(967)}_i = 2`$.

## Scope

The two cited theorems are assumptions, not proofs. Delaveau's reported verification for primes below $`10^{16}`$ and the stabilization order 969 are not formalized; only the specific witness is. Neither the written results nor this module say anything about the left diagonal as the depth grows, which is Gilbreath's conjecture itself.
