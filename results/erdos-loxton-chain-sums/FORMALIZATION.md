# Lean formalization of the primorial power bound

The module [`ErdosLoxtonChainSums.lean`](../../lean/Conjectures/ErdosLoxtonChainSums.lean) proves an affirmative answer to the Erdős–Loxton primorial power question, the power-bound consequence drawn at the end of [PROOF.md](PROOF.md), §3: for every fixed exponent $`0\lt\delta\lt1`$, all sufficiently large primorials $`m`$ have at least $`m^\delta`$ different integers $`1\le n\le m`$ that are sums of strictly increasing divisor chains of $`m`$.

**Lean excerpt**

```lean
theorem ErdosLoxtonChainSums.primorial_power_lower_bound (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      (firstPrimeProduct h : ℝ) ^ δ ≤ (chainSumCount (firstPrimeProduct h) : ℝ)
```

The definitions are the ones used by the formal statement of the problem.

**Lean excerpt**

```lean
noncomputable def firstPrimeProduct (h : ℕ) : ℕ :=
  ∏ i ∈ Finset.range h, Nat.nth Nat.Prime i

def HasChainSum (m n : ℕ) : Prop :=
  ∃ (k : ℕ) (a : Fin (k + 1) → ℕ),
    (∀ i, 0 < a i) ∧ StrictMono a ∧
    (∀ i j : Fin (k + 1), i < j → a i ∣ a j) ∧
    a (Fin.last k) ∣ m ∧ (∑ i, a i) = n

noncomputable def chainSumCount (m : ℕ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ∧ HasChainSum m n}
```

Here `firstPrimeProduct h` is the product of the first $`h`$ primes, a chain has $`k+1\ge1`$ parts, and `chainSumCount m` is $`R(m)`$ from the written proof. The threshold `H` depends on $`\delta`$.

## What the proof formalizes

* For a list `u` of primes, `chainList u` lists the products of its proper suffixes, and `csum u` is their sum. Reversed, this is a chain $`a_1\mid\cdots\mid a_k\mid m`$ of strictly increasing divisors (`hasChainSum_csum`), with $`\mathtt{csum}\,u\lt m`$ (`csum_tail`).
* The group of a prime is `grp`: the prime $`2`$ alone, and every odd prime $`p`$ in the dyadic group $`\lfloor\log_2 p\rfloor`$. Two different orderings of the same primes whose groups weakly increase have different sums (`csum_inj`). At the first disagreement $`p\lt r`$ both are odd primes of one group, so $`r\ge p+2`$ and $`r\lt2a`$ where $`a=2^{\lfloor\log_2 r\rfloor}`$ is the lower endpoint of the dyadic group. A geometric-series estimate (`csum_tail`) bounds the remaining sum below $`aM/((a-1)r)\le M/p`$. This is the argument of PROOF.md §2, with $`2`$ in its own group instead of the case split for $`\{2,3\}`$.
* If the primes fall into at most $`J`$ groups, at least $`h!/J^h`$ orderings have weakly increasing groups (`card_sortedOrders`, by induction on the number of groups using $`\binom{a+b}{b}J^b\le(J+1)^{a+b}`$). This replaces the weighted multinomial count of PROOF.md §2 by a coarser one that is still enough for every $`\delta\lt1`$.
* `factorial_le_mul_chainSumCount`: if the first $`h`$ primes are at most $`n`$, then $`h!\le(\lfloor\log_2n\rfloor+1)^h\,R(m)`$.
* Mathlib's Chebyshev lower bound `Chebyshev.pi_ge'` gives, for fixed $`\theta\gt1`$ and large $`h`$, that the first $`h`$ primes are at most $`h^\theta`$ (`nth_prime_le`). Taking $`\theta=(1+\delta)/(2\delta)`$ gives $`m\le(h^\theta)^h`$ and a number of groups $`J=O(\log h)`$. With $`h^h\le e^h h!`$ this yields $`m^\delta\le R(m)`$.

## Scope

Covered: the power question, $`m^\delta\le R(m)`$ for each fixed $`0\lt\delta\lt1`$ and all sufficiently large $`h`$, with $`R(m)`$ counting all chain lengths. Not covered: Theorem 1's estimate $`\log(m/A)=h\log\log h+O(h)`$, the maximum-length count $`R_h(m)`$, a single positive exponent valid for every $`h\ge1`$, the finite bounds (1), and Theorem 2 with the rest of PROOF.md §§4–9, including $`R(m)^{1/h}\sim h/(e\log2)`$.

The module depends only on Mathlib and has no unproved assumptions.

## Checks

The module builds with `lake build Conjectures.ErdosLoxtonChainSums` and compiles with `-DwarningAsError=true`. `#print axioms ErdosLoxtonChainSums.primorial_power_lower_bound` reports `propext`, `Classical.choice` and `Quot.sound`. The formal statement was also checked to agree with the `primorial_power_lower_bound` goal of the mission `erdos-loxton-primorial-powers`, using the same definitions.
