# Lean formalization of McCrea's conjecture

The theorem of the [written proof](PROOF.md), Section 1, is formalized for every $`k\ge3`$. No step is left as a hypothesis. The source's generating functions are not assumed either: what the proof needs from them is derived from the definition of a partition. Everything is in [`McCreaSingleCrossover.lean`](../../lean/Conjectures/McCreaSingleCrossover.lean), in the namespace `McCreaSingleCrossover`.

## Definitions

* A partition is a multiset of natural numbers. `IsPartition s` says that `s` is nonempty and that all its elements are positive. `isPartition_iff_natPartition` shows that these are exactly the part multisets of Mathlib's `Nat.Partition m` with $`m\ne0`$.
* `partitionPerimeter s` is the largest part plus the number of parts minus one.
* `FD j k n` is $`\mathrm{FD}_{j,k}(n)`$, the number of partitions of perimeter $`n`$ with exactly $`j`$ distinct part sizes of multiplicity at least $`k`$.
* `FO j k n` is $`\mathrm{FO}_{j,k}(n)`$, the number of partitions of perimeter $`n`$ with exactly $`j`$ distinct occurring part sizes divisible by $`k`$.
* `⌊x * n⌋₊` is $`\lfloor xn\rfloor`$ as a natural number, for real $`x\gt0`$.

Both counts are cardinalities of sets of multisets. `finite_perimeter` proves that only finitely many partitions have a given perimeter, so the counts are never the default value that Lean gives to an infinite set.

## The theorem

`mccrea_single_crossover`: for every $`k\ge3`$ there is exactly one real $`c`$ with $`2^{-k-1}\lt c\lt1/(4k)`$ such that

* for every real $`x`$ with $`2^{-k-1}\lt x\lt c`$, $`\mathrm{FO}_{\lfloor xn\rfloor,k}(n)\lt\mathrm{FD}_{\lfloor xn\rfloor,k}(n)`$ for all sufficiently large $`n`$;
* for every real $`x`$ with $`c\lt x\lt1/(4k)`$, $`\mathrm{FD}_{\lfloor xn\rfloor,k}(n)\lt\mathrm{FO}_{\lfloor xn\rfloor,k}(n)`$ for all sufficiently large $`n`$.

**Lean excerpt**

```lean
theorem mccrea_single_crossover (k : ℕ) (hk : 3 ≤ k) :
    ∃! c : ℝ, 1 / (2 : ℝ) ^ (k + 1) < c ∧ c < 1 / (4 * (k : ℝ)) ∧
      (∀ x : ℝ, 1 / (2 : ℝ) ^ (k + 1) < x → x < c →
        ∀ᶠ n : ℕ in atTop, FO ⌊x * n⌋₊ k n < FD ⌊x * n⌋₊ k n) ∧
      (∀ x : ℝ, c < x → x < 1 / (4 * (k : ℝ)) →
        ∀ᶠ n : ℕ in atTop, FD ⌊x * n⌋₊ k n < FO ⌊x * n⌋₊ k n)
```

As in the written theorem, the threshold for $`n`$ may depend on $`k`$ and $`x`$, and nothing is said about $`x=c`$.

## The statement for multiplicity vectors

`unique_crossover` is the [Prove2Me goal](../../integrations/prove2me/missions/mccrea-single-crossover/goal.lean) for this conjecture. Its counts `countD` and `countO` run over vectors `Fin n → Fin (n + 1)`, where the entry at `i` is the multiplicity of the part `i + 1`. The [definitions of that goal](../../integrations/prove2me/Definitions/Def_Prove2MeFixedPerimeter.lean) are restated in the module.

**Lean excerpt**

```lean
theorem unique_crossover (k : ℕ) (hk : 3 ≤ k) :
    let a := 1 / (2 : ℝ)^(k+1)
    let b := 1 / (4 * (k : ℝ))
    ∃! c : ℝ, a < c ∧ c < b ∧
      (∀ x : ℝ, a < x → x < c → ∃ N : ℕ, ∀ n ≥ N,
        countO (Nat.floor (x*n)) k n < countD (Nat.floor (x*n)) k n) ∧
      (∀ x : ℝ, c < x → x < b → ∃ N : ℕ, ∀ n ≥ N,
        countD (Nat.floor (x*n)) k n < countO (Nat.floor (x*n)) k n)
```

It follows from the first theorem and two equalities, `FD_eq_countD` for $`k\ge1`$ and `FO_eq_countO` for every $`k`$. Both come from the bijection between multiplicity vectors and partitions of perimeter $`n`$ (`toPartition_injective`, `exists_toPartition`).

## How the proof goes

The Lean proof uses the rate functions of PROOF.md, but reaches them without a local limit theorem.

1. A partition with largest part $`L`$ is a vector of multiplicities $`p_1,\dots,p_L`$, and its perimeter plus one is $`\sum_i(p_i+1)`$. `V mark r L j` is the sum of $`r^{\sum_i(p_i+1)}`$ over all vectors of length $`L`$ with $`j`$ marked entries. Splitting off the last entry gives the recurrences `V_succ_zero` and `V_succ_succ`.
2. Let $`F`$ be $`F_D`$ or $`F_O`$ from PROOF.md, equations (2) and (4), and let $`0\lt r\lt1`$ with $`S(r)\lt1`$ or $`g(r)\lt1`$ respectively. If $`N_j(n)`$ is the corresponding count, then for all $`n`$ and $`j`$

   ```math
   N_j(n)\,r^{n+1}\le C(n+1)F(r)^j,\qquad
   r^2F(r)^j\le\sum_{m\ge0}N_j(m)\,r^{m+1},
   ```

   where $`C`$ depends only on $`k`$ and $`r`$, and the second bound holds whenever the series converges. These are `upper_D`, `upper_O`, `lower_D` and `lower_O`.
3. For $`j\ge1`$ the counts are nondecreasing in $`n`$, because one can add a copy of the smallest marked part (`cnt_mono`).
4. `Growth.tendsto_log` turns these facts into the growth rate. Let $`\rho`$ be the saddle point for the density $`x`$. At a point $`r`$ slightly below $`\rho`$, the bounds at $`\rho`$ and at a point below $`r`$ show that perimeters above $`n`$, and perimeters well below $`n`$, contribute a negligible part of the series. By step 3 the remaining terms are controlled by the count at $`n`$ itself.
5. `exists_rate_FD` and `exists_rate_FO` give equations (11) and (15): for $`0\lt x\lt1/(k+1)`$ the limit of $`\frac1n\log\mathrm{FD}_{\lfloor xn\rfloor,k}(n)`$ exists, and likewise for $`\mathrm{FO}`$. Each limit is continuous in $`x`$, increases strictly up to $`x=2^{-k-1}`$ or $`x=1/(4k)`$ respectively, equals $`\log2`$ there, and decreases strictly afterwards.
6. The difference of the two rates therefore decreases strictly on $`[2^{-k-1},1/(4k)]`$ from a positive to a negative value, and $`c`$ is its zero. A second transition density would give opposite strict inequalities at a point between the two.

## Coverage and checks

The theorem of Section 1 is covered in full, for every integer $`k\ge3`$ and every real density in the open interval. Some intermediate statements of PROOF.md are stronger than what this proof uses, and they are not formalized: the identities (1) and (3) between power series, the asymptotic formula (6) with its constant, and the derivative formulas (12) and (13).

`lake build Conjectures.McCreaSingleCrossover` succeeds under the package's 4.5 GB memory limit. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `mccrea_single_crossover`, `unique_crossover`, `exists_rate_FD` and `exists_rate_FO`. The file contains no `sorry`, custom axiom or `native_decide`.

Two further checks were run outside the module. The Prove2Me goal compiles with `McCreaSingleCrossover.unique_crossover k hk` as its proof, against its own definitions. Evaluating `countD` and `countO` in Lean for $`k\in\{2,3\}`$, $`1\le n\le6`$ and $`0\le j\le3`$ gives the same values as the enumeration in [`verify.py`](verify.py).
