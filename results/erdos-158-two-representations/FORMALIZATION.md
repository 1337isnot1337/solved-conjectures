# Lean formalization of the two-representation results

[Results](README.md) · [Construction](power.md) · [Digit restriction](boxes.md)

The Lean development proves the theorem of [power.md](power.md), its corollary on the exponent, and Theorem 1 of [boxes.md](boxes.md) with the two consequences stated after it. It has no unproved hypotheses. The square-root lower-limit question of Erdős Problem 158 is still open, and nothing here settles it.

## The construction

`Erdos158TwoRepresentations.exists_two_representation_set` states the theorem of [power.md](power.md) in one piece. There are a set $`A`$ of positive integers and a real constant $`C`$ such that every integer has at most two representations $`a+b`$ with $`a,b\in A`$ and $`a\le b`$, and for all sufficiently large real $`x`$

```math
x^{\sqrt6-2}\exp(-C\sqrt{\log x})\le \#(A\cap[1,x])\le x^{\sqrt6-2}.
```

**Lean excerpt**

```lean
theorem exists_two_representation_set :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, {x : ℕ × ℕ | x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 ≤ x.2 ∧ x.1 + x.2 = n}.encard ≤ 2) ∧
      ∃ C : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
        x ^ (√6 - 2) * Real.exp (-C * √(Real.log x)) ≤
            ({a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard : ℝ) ∧
          ({a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard : ℝ) ≤ x ^ (√6 - 2)
```

`exists_two_representation_set_exponent` gives a set with the same representation property for which $`\log A(x)/\log x`$ tends to $`\sqrt6-2`$ as the real variable $`x`$ grows.

The representation condition uses the extended cardinality of the set of ordered pairs with $`a\le b`$, so a pair of equal summands counts once. Integers below zero are not sums of positive integers and need no separate clause.

The proof keeps the structure of the written one and changes four steps.

- The random shift of each digit is a linear combination of earlier raw digits modulo a prime $`M_i\ge2q_i`$. There is no rounding.
- The sphere condition gives a nonzero integer minor of size at most $`2^{2k+3}`$. The distinct primes $`M_i`$ that divide it have a product no larger than that, which bounds the loss at positions where the two conditions are dependent.
- Block $`k`$ consists of primes in $`(N_{k-1},N_k]`$, where $`N_k`$ is the integer part of $`Q_k^{\alpha}2^{-5k}`$. Mathlib's lower Chebyshev bound for the prime counting function then replaces the prime number theorem.
- The coefficients are chosen with an infinite product of uniform measures on finite rows, Markov's inequality and the Borel–Cantelli lemma.

## The digit restriction

`Boxes.digit_restriction` is Theorem 1 of [boxes.md](boxes.md). For $`0\lt\epsilon\lt1/2`$ there is a constant $`K`$, independent of the divisibility chain $`\mathcal D`$, of $`A`$ and of $`J\ge1`$, with

```math
\sum_{j=J}^{2J}\sup_{S,M,t}\frac{|S|^2}{2^j}2^{-2I_{M,t}(S)}\le K
```

whenever every integer has at most three representations $`a+b`$ with $`a\le b`$ in $`A`$. The supremum runs over nonempty finite $`S\subseteq A\cap[0,2^j)`$, integers $`t`$ and cuts $`M\in\mathcal D`$ with $`2^{\epsilon j}\le M\le2^{(1-\epsilon)j}`$. An empty supremum is zero. `Boxes.digit_restriction_two` is the case of at most two representations.

`Boxes.mutualInfo S M t` is the mutual information in bits of $`(n+t)\bmod M`$ and $`\lfloor(n+t)/M\rfloor`$ for a uniform element $`n`$ of $`S`$. It is defined from the entropies of the two coordinates by the formula in [boxes.md](boxes.md).

- `Boxes.exceptional_scales` proves that at most $`Kc^{-2}J2^{-2u}`$ scales $`J\le j\le2J`$ admit a choice with $`|S|\ge c2^{j/2}`$ and $`I_{M,t}(S)\le\tfrac12\log_2J-u`$.
- `Boxes.counterexample_digit_dependence` assumes $`A(x)\ge c\sqrt x`$ for all large $`x`$ and at most three representations of every integer. For each $`\delta\gt0`$, the proportion of scales $`J\le j\le2J`$ at which some allowed cut and translation give the prefix $`A\cap[0,2^j)`$ mutual information at most $`(\tfrac12-\delta)\log_2j`$ tends to zero.

## What is not covered

- Theorem 2 of [boxes.md](boxes.md), the general box estimate in $`k`$ coordinates with multiplicity $`g`$. The Lean proof treats two coordinates, multiplicity three and consecutive digit blocks, which is what Theorem 1 needs.
- The remark in [boxes.md](boxes.md) on point sets that fill a fixed fraction of a product set.
- The literature comparison in [power-review.md](power-review.md), and the finite checks in the two Python scripts.

## Axioms and sources

All six theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Construction source](../../lean/Conjectures/Erdos158TwoRepresentations.lean) · [Digit restriction source](../../lean/Conjectures/Erdos158TwoRepresentations/Boxes.lean)
