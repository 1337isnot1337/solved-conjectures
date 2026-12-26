# Lean formalization of the bounded component

**Status: partial.** This page covers three bounded statements from the [written proofs](proof.md) of the explicit family $`x+y=kz`$ (Ruzsa's Problem 2.8 specialised here). The general criterion, the exact values of $`R_k`$ for even $`k`$ other than $`2`$, and the upper bound $`R_4\le2/5`$ are not formalized. The upper bound for $`k=4`$ uses Kneser's addition theorem, which Mathlib lacks.

Source: [`RuzsaPeriodicAttainment.lean`](../../lean/Conjectures/RuzsaPeriodicAttainment.lean), namespace `RuzsaPeriodicAttainment`.

## Definitions

Residues modulo $`m`$ are the elements of `Finset.range m`. A set $`A`$ is free if no $`x,y,z\in A`$ (repetitions allowed) satisfy $`x+y\equiv kz\pmod m`$. Then $`r_k(m)`$ is the maximum size of a free set, and the densities $`r_k(m)/m`$ for $`m\ge2`$ form `ratioSet k`, whose supremum is $`R_k`$.

**Lean excerpt**

```lean
def Free (k m : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range m ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ (x + y ≡ k * z [MOD m])

def rk (k m : ℕ) : ℕ :=
  ((Finset.range m).powerset.filter (Free k m)).sup Finset.card

def ratioSet (k : ℕ) : Set ℚ := {q | ∃ m : ℕ, 2 ≤ m ∧ q = (rk k m : ℚ) / m}
```

## Theorems proved

For every $`k`$ and $`m`$, a free set has density at most $`1/2`$, because $`A`$ and $`kz-A`$ are disjoint for any $`z\in A`$.

**Lean excerpt**

```lean
theorem free_density_le_half {k m : ℕ} {A : Finset ℕ} (h : Free k m A) : 2 * A.card ≤ m
theorem rk_le_half (k m : ℕ) : 2 * rk k m ≤ m
theorem density_le_half (k : ℕ) : ∀ q ∈ ratioSet k, q ≤ 1 / 2
```

For odd $`k`$ the odd residues modulo $`2`$ are free, so $`r_k(2)=1`$ and $`R_k=1/2`$ is attained.

**Lean excerpt**

```lean
theorem rk_two_of_odd {k : ℕ} (hk : Odd k) : rk k 2 = 1
theorem R_odd {k : ℕ} (hk : Odd k) : IsGreatest (ratioSet k) (1 / 2)
```

For $`k=2`$ the choice $`x=y=z`$ is always a solution, so $`r_2(m)=0`$ and $`R_2=0`$ is attained at every modulus.

**Lean excerpt**

```lean
theorem rk_k_two (m : ℕ) : rk 2 m = 0
theorem R_two : IsGreatest (ratioSet 2) 0
```

For $`k=4`$ a finite check gives $`r_4(5)=2`$, witnessed by $`\{1,4\}`$, hence the lower bound $`R_4\ge2/5`$.

**Lean excerpt**

```lean
theorem free_four_five : Free 4 5 {1, 4}
theorem rk_four_five : rk 4 5 = 2
theorem two_fifths_mem_ratioSet_four : (2 / 5 : ℚ) ∈ ratioSet 4
```

## Not covered

The remaining rows of the table in the [landing page](README.md) (the upper bound $`R_4\le 2/5`$, the primes $`p\equiv3\pmod4`$ case, twice an odd number, multiples of four) and the general analytic criterion are written proofs only. The proofs here have no `sorry` and use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
