# Lean formalization of the reciprocal growth theorem

The target is the theorem in [the written proof](reciprocal-growth.md). It is proved in full, with no hypothesis, in two modules.

* [`ErdosConsecutiveReciprocalGrowth.lean`](../../lean/Conjectures/ErdosConsecutiveReciprocalGrowth.lean) carries out the construction. It proves the theorem from one hypothesis, `FordHypothesis`, on the number of integers with a divisor in $`(y,8y]`$.
* [`ErdosReciprocalGrowthDivisorBound.lean`](../../lean/Conjectures/ErdosReciprocalGrowthDivisorBound.lean) proves that hypothesis and restates the theorem and its corollary without it.

The final statements are `ErdosReciprocalGrowthDivisorBound.erdos_consecutive_reciprocal_growth` and its corollary `ErdosReciprocalGrowthDivisorBound.erdos_consecutive_reciprocal_growth_unbounded`. Both depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The modules have no `sorry` and no custom axioms.

**Lean excerpt**

```lean
theorem erdos_consecutive_reciprocal_growth :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ m s e : ℕ, s + 2 ≤ e → a m ≠ ∑ i ∈ Finset.Ico s e, a i) ∧
      ∃ c₁ c₂ x₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, x₀ ≤ x →
        c₁ * Real.log (Real.log x) ^ 2 ≤ recipSum (Set.range a) x ∧
        recipSum (Set.range a) x ≤ c₂ * Real.log (Real.log x) ^ 2
```

In words, the theorem says that there is a strictly increasing sequence $`a`$ of positive integers in which no term $`a_m`$ equals the sum of two or more consecutive terms $`a_s+\dots+a_{e-1}`$, for any indices. There are also constants $`c_1,c_2\gt 0`$ and $`x_0`$ such that for every real $`x\ge x_0`$

```math
c_1(\log\log x)^2\le\sum_{a\in A,\ a\lt x}\frac1a\le c_2(\log\log x)^2 ,\qquad A=\{a_n\}.
```

Here `recipSum A x` is the sum of $`1/m`$ over the natural numbers $`m\lt x`$ that lie in $`A`$. It is a sum over the actual set $`A\cap[0,x)`$ and involves no truncation. The corollary states that for some such sequence the quotient of this sum by $`\log\log x`$ tends to infinity as $`x\to\infty`$, so Erdős's suggested order $`\log\log x`$ is exceeded by an unbounded factor.

## The divisor estimate

`FordBound C δ y₀` says that for all natural numbers $`y\ge y_0`$ and $`Z\ge y^2`$, at most $`CZ/(\log y)^\delta`$ integers $`m\in[1,Z]`$ have a divisor $`r`$ with $`y\lt r\le 8y`$. `FordHypothesis` asserts this for some $`\delta\gt 0`$, $`C`$ and $`y_0`$. The theorem `fordHypothesis` proves it. It follows from `exists_fordBound`, which gives the exponent of the written proof.

**Lean excerpt**

```lean
noncomputable def divisorExponent : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2

theorem exists_fordBound : ∃ C : ℝ, FordBound C divisorExponent 2
```

So with $`\delta=1-(1+\log\log 2)/\log 2`$ there is a constant $`C`$ for which the bound holds for all natural numbers $`y\ge 2`$ and $`Z\ge y^2`$. This is display (1) of the written proof for natural $`y`$ and $`Z`$, the only values that the construction uses.

The written proof takes (1) from [Ford, Corollary 2](https://arxiv.org/pdf/math/0401223v5#page=6), whose bound has a further factor of order $`(\log\log y)^{-3/2}`$. The formalization does not use Ford's theorem. Its proof of (1) is elementary and does not give the further factor. The exponent $`\delta`$ is the one that Erdős found in 1960 for the density of the integers with a divisor in $`(y,2y]`$, as the introduction of Ford's paper explains.

Let $`\Omega_y(m)`$ be the number of prime factors of $`m`$ that are at most $`y`$, counted with multiplicity (`omegaLE y m`).

* `sum_pow_omegaLE_le` treats a fixed $`v`$ with $`1\le v\lt 2`$. The sum of $`v^{\Omega_y(m)}`$ over $`1\le m\le Z`$ is at most $`CZ(\log y)^{v-1}`$ for all $`y\ge 2`$ and all $`Z`$, where $`C`$ depends only on $`v`$. The primes up to $`y`$ are added one at a time.
* `sum_pow_omegaLE_le_of_le_one` treats a fixed $`u`$ with $`0\lt u\le 1`$. The sum of $`u^{\Omega_y(m)}`$ over $`1\le m\le S`$ is at most $`CS(\log y)^{u-1}`$ whenever $`2\le y\le S`$, where $`C`$ depends only on $`u`$. It combines the mean value inequality `sum_mul_log_le` with an Euler product. That inequality follows from $`\log n=\sum_{d\mid n}\Lambda(d)`$ and Chebyshev's upper bound for $`\psi`$, both in Mathlib.
* `card_many_prime_factors_le` counts the $`m\le Z`$ with $`\Omega_y(m)\ge\log\log y/\log 2`$ by the first bound with $`v=1/\log 2`$.
* `card_hasDivIn_few_prime_factors_le` counts the $`m\le Z`$ with $`\Omega_y(m)\le\log\log y/\log 2`$ that have a divisor $`r\in(y,8y]`$. It writes $`m=rs`$ and applies the second bound with $`u=1/(2\log 2)`$, once to $`s`$ and once to $`r`$.

For a constant $`C`$ and all $`y\ge 2`$, each of the two counts is at most $`CZ/(\log y)^\delta`$, the first for every $`Z`$ and the second for $`Z\ge y^2`$. The upper bound for sums of $`1/p`$ over primes is `tail_bound` in [`Mertens.lean`](../../lean/Conjectures/Erdos1188CoveringSystems/Mertens.lean), from the formalization of [another result in this repository](../erdos-1188-covering-systems/README.md). The lemmas `sum_inv_sq_le'` and `markov_card` come from [`Count.lean`](../../lean/Conjectures/Erdos1188CoveringSystems/Count.lean) in the same directory.

## The construction

The first module formalizes the rest of the written proof.

* `repair` is the symmetric-replacement lemma of Section 1. Take $`N=2^m`$ cells of four integers starting at $`a`$ and a forbidden set $`T`$ meeting $`[a,a+4N)`$ in at most $`N/2`$ points. Then there is an increasing list of $`N`$ allowed integers in that interval with the reference total. It also gives a set $`E`$ of at most $`4\lvert T\cap[a,a+4N)\rvert`$ indices outside which the prefix sums equal those of $`a+1,a+5,\dots`$.
* `core_count` is the counting step of Section 2. A window of such a core whose endpoints have reference prefix sums is divisible by its length. Every other window has an endpoint in $`E`$.
* `block_step`, `block_loop` and `stage` carry out Section 3. They choose the singleton $`u`$, define the forbidden set from window and suffix sums, apply the repair and prove admissibility. They also prove the recursive bound on forbidden values using the divisor estimate and the inequality `combine`.
* `exists_chain`, `Chain` and `seqOf` carry out Section 4. They concatenate the stages into one infinite sequence and prove the consecutive-sum condition for all indices. They also bound `recipSum` between the reciprocal sums of completed stages. `loglog_bounds` converts these bounds into the stated $`(\log\log x)^2`$ bounds.

The sequence is built by `Classical.choice` (via `choose!`), stage by stage. It is a genuine construction of the object that the theorem quantifies, but it is not a computable function.

## Differences from the written proof

The divisor estimate (1) is proved as described above instead of being quoted.

The parameters differ from Section 2 but are of the same kind. Stage $`t`$ uses $`X=2^{5^t}`$ instead of $`2^{3^t}`$, $`D=2^{4^t}`$ instead of $`2^{\lfloor\sqrt L\rfloor}`$, intervals $`[M_i,2M_i)`$ with $`M_i=X^2D^i`$, and $`\lfloor t/K\rfloor`$ intervals, where $`K`$ is chosen from $`\delta`$ so that $`17\le(2^\delta)^K`$. This only changes constants. The crude separations simplify the counting of sums that cross pieces of the construction, and the factor $`17`$ in the recursive bound is the same as in the written proof. There the number of intervals is $`k=\lfloor\delta\log L/(4\log 17)\rfloor`$, so that $`17^k\le L^{\delta/4}`$; in the formalization the choice $`17\le(2^\delta)^K`$ plays the same role.

## Not covered

No step of the theorem is assumed. Ford's sharper bound and its matching lower bound are not proved, and neither is needed. A separate public development for [Erdős problem 446](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos446.lean) states Ford's order of magnitude for the density of integers with a divisor in $`(n,2n)`$. It is not used here and has not been checked for this page.

The written proof's remark that the sequence has logarithmic density zero is not stated in Lean. It follows from the upper bound. The open questions listed in the [scope section](README.md#scope-and-verification), namely the optimal order and Erdős problem 839, are not addressed.
