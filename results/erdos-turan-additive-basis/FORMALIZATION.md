# Lean formalization of the reflected-pattern obstruction

The module [`Conjectures.ErdosTuranReflectedPatterns`](../../lean/Conjectures/ErdosTuranReflectedPatterns.lean) formalizes Sections 1–3 of the [reflected-pattern note](REFLECTED-PATTERNS.md). It proves both fixed-set theorems there: the self cap of four with the factor $`8(d+1)^3`$, and the exact binomial bound with self cap six. It uses no `sorry` and adds no axioms. Both main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

* `rep D U s` is $`r_{D,U}(s)`$: the `Set.ncard` of ordered pairs $`(a,u)\in D\times U`$ with $`a+u=s`$. The self count is `rep D D s`. Sets are arbitrary `Set ℕ`.
* `F d k` is $`\sum_{i\lt k}\binom di`$, written with `Nat.choose`.
* `IncGaps S` (`DecGaps S`) says that every triple $`a\lt b\lt c`$ of the finite set `S`, consecutive or not, has $`b-a\lt c-b`$ (respectively $`c-b\lt b-a`$).
* `IsBasisOrderTwo A` says that every sufficiently large integer is $`a+b`$ with $`a,b\in A`$, repetition allowed. `BoundedRep A` says that `rep A A` is bounded.

## Main theorems

`reflected_patterns_self_cap_four` is Section 3. There is an infinite $`D\subseteq\mathbb N`$ with $`r_D(s)\le4`$ for every $`s`$. For every $`U\subseteq\mathbb N`$ and every $`k`$, if $`r_{D,U}(s)\le k`$ for all $`s`$, then

```math
 |U\cap[x,x+2^d)|\le 8(d+1)^3\sum_{i=0}^{k-1}\binom di\qquad(x,d\ge0).
```

No `A` with `IsBasisOrderTwo A` and `BoundedRep A` contains $`D`$. More generally, for every integer $`t`$ and every finite set $`E`$, such an `A` cannot contain every nonnegative $`a+t`$ with $`a\in D\setminus E`$. So the translate of $`D`$ is excluded even after finitely many of its elements are discarded.

**Lean excerpt**

```lean
theorem reflected_patterns_self_cap_four :
    ∃ D : Set ℕ, D.Infinite ∧ (∀ s, rep D D s ≤ 4) ∧
      (∀ U : Set ℕ, ∀ k : ℕ, (∀ s, rep D U s ≤ k) → ∀ x d : ℕ,
        (U ∩ Set.Ico x (x + 2 ^ d)).ncard ≤ 8 * (d + 1) ^ 3 * ∑ i ∈ range k, d.choose i) ∧
      (∀ A : Set ℕ, IsBasisOrderTwo A → BoundedRep A → ¬ D ⊆ A) ∧
      (∀ A : Set ℕ, IsBasisOrderTwo A → BoundedRep A → ∀ t : ℤ, ∀ E : Set ℕ, E.Finite →
        ¬ ∀ a ∈ D, a ∉ E → ∀ b : ℕ, (b : ℤ) = a + t → b ∈ A)
```

`reflected_patterns_self_cap_six` is Section 2. It has the same five clauses with self cap six in place of four and the exact bound $`|U\cap[x,x+2^d)|\le\sum_{i\lt k}\binom di`$ in place of the factor $`8(d+1)^3`$. It includes both the containment exclusion and the translate exclusion.

**Lean excerpt**

```lean
theorem reflected_patterns_self_cap_six :
    ∃ D : Set ℕ, D.Infinite ∧ (∀ s, rep D D s ≤ 6) ∧
      (∀ U : Set ℕ, ∀ k : ℕ, (∀ s, rep D U s ≤ k) → ∀ x d : ℕ,
        (U ∩ Set.Ico x (x + 2 ^ d)).ncard ≤ ∑ i ∈ range k, d.choose i) ∧
      (∀ A : Set ℕ, IsBasisOrderTwo A → BoundedRep A → ¬ D ⊆ A) ∧
      (∀ A : Set ℕ, IsBasisOrderTwo A → BoundedRep A → ∀ t : ℤ, ∀ E : Set ℕ, E.Finite →
        ¬ ∀ a ∈ D, a ∉ E → ∀ b : ℕ, (b : ℤ) = a + t → b ∈ A)
```

The interval bounds hold for every $`k`$, including $`k=0`$. The note states them for $`k\ge1`$.

## Proof components

* **Reflection** (`pair_count_le_two`). Two increasing-in-gaps finite sets have at most two pairs with a given sum.
* **Pascal-sum bound** (`extraction`). Suppose a finite set lies in $`[x,x+2^d)`$ and has no decreasing-in-gaps subset of size $`k+1`$. Then it has at most $`F(d,k)`$ elements. The proof is the note's induction on $`k`$ over the dyadic shells $`[m+2^i,m+2^{i+1})`$ above the least point $`m`$, with Pascal's identity (`F_pascal_sum`).
* **Carry-free mixed radix** (`digit_val`, `val_digit`, `digit_add`). The radices are $`8v_i`$ with $`v_i=2^{2^i}`$. A payload has every digit $`i`$ below $`v_i`$.
* **Self cap four** (`rep_D_D_le_four`). The set `D` contains $`\mathrm{tag}(m_S)+S`$ for every finite increasing-in-gaps set $`S`$ of payloads. Here $`m_S`$ is `Encodable.encode S` and the tag of $`m`$ is the single digit $`2v_m`$ at position $`m`$. In any sum of two elements the quotients of the digits by $`2v_i`$ recover the two tag positions (`key_pair`, `pair_recover`). Reflection then bounds each order by two.
* **Digit classes** (`interval_bound`, `class_card_le`). Let $`h`$ be the binary length of $`d`$. Then $`P_h\ge2^d`$ and $`8^h\le8(d+1)^3`$ (`exists_digits`). The points of the interval are grouped by the $`h`$ digit quotients of $`u-x`$ by $`v_i`$. Within a class, a decreasing-in-gaps subset $`Y`$ reflects to a pattern of payloads, with complementary digits $`v_i-1-p_i`$. That pattern is one block of `D`, so $`|Y|\le k`$.
* **Block placement** (`rep_D6_D6_le_six`, `interval_bound_D6`). The set `D6` places a translate of the $`m`$-th finite increasing-in-gaps set at $`2E_m+w_m+1`$. Here $`E_m`$ bounds the earlier blocks and $`w_m`$ is the pattern's maximum. A sum determines the largest block index of its representations (`max_idx_eq`). Every decreasing-in-gaps subset of `D6` has at most three points (`dec_card_le_three`), which gives six ordered pairs.
* **Bases** (`basis_lower`, `not_basis_of_poly`, `not_basis_of_contains_translate_of_bound`). A basis has $`|A\cap[0,N)|^2\ge N-N_0`$. A polynomial bound in $`d`$ on $`|A\cap[0,2^d)|`$ contradicts this, through $`n^M/2^n\to0`$. For translates, the set $`U=A-t`$ has mixed count at most $`C+|E|+|t|`$.

## Differences from the written construction

The note labels pattern $`m`$ by a greedy Sidon sequence with $`b_m=O(m^4)`$. The Lean proof uses the Sidon labels $`b_m=2^m`$, indexed by the encoding of the pattern, so $`T(b_m)`$ is the single digit $`2v_m`$. The growth of the labels matters only for the quantitative Section 4, which is not formalized. The Lean set also includes the empty pattern, which contributes nothing.

Section 2 also differs from the note in two ways.

* **Enumeration.** The note lists the nonempty increasing-in-gaps patterns with minimum zero. The Lean set `D6` uses `pat m`, which decodes $`m`$ to a finite set with `Encodable.decode`. It returns that set when it is increasing in gaps, and the empty set otherwise. So every finite increasing-in-gaps set appears, whatever its minimum, and some blocks are empty. In particular the reflected pattern $`\max Y-Y`$ used in the interval bound still appears.
* **Translate.** The note places pattern $`m`$ at a translate $`t\gt 2M+w`$, where $`M`$ is the maximum of the earlier blocks and $`w`$ is the pattern's maximum. Lean uses the explicit value $`2E_m+w_m+1`$, where $`E_m`$ is an upper bound for the earlier blocks ($`E_0=0`$, $`E_{m+1}=2E_m+2w_m+1`$). Since $`E_m\ge M`$, this value still satisfies the note's placement condition.

These choices change only the witnesses, not the statements.

## Not formalized

* Section 4: the quantitative bound $`\max_{s\le X}r_{D',A}(s)\ge c\sqrt{\log X}`$.
* Section 5: the finite obstruction against a short list of possible next stages.
* The [multiple context-free grammar growth theorem](GRAMMARS.md) and the [branching-program counting theorem](FINITE-PREFIX-COMPLEXITY.md).
* The unrestricted Erdős–Turán conjecture, which remains open.

## Checking

```sh
cd lean && lake build Conjectures.ErdosTuranReflectedPatterns
```

This builds with Lean 4.35.0 and Mathlib v4.35.0 under the package's `-M4500` limit. `#print axioms` for both main theorems reports only `propext`, `Classical.choice` and `Quot.sound`, and both are in the axiom audit of `scripts/verify_lean.sh`.
