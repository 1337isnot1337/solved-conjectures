# Lean formalization

Source: [AlladiErdosHoggattPartitions.lean](../../lean/Conjectures/AlladiErdosHoggattPartitions.lean), namespace `AlladiErdosHoggattPartitions`. It formalizes Theorems 1, 2 and 3 of the [written proof](PROOF.md). It uses no `sorry`, custom axiom or `native_decide`; the theorems named below depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Model

A partition into two classes is a colouring of the positive integers with two colours. `Avoids S c` says that distinct positive integers with sum in $`S`$ get different colours. `SaturatedForSums S` says that $`S`$ is avoidable and that no missing $`m\ge3`$ can be added. `HasUniquePartition S` says that there is one avoiding colouring up to interchanging the colours. The inductive predicate `Len S` is the set $`T`$ of closed lengths, and `len_iff_mem_all_closed` shows that it is the intersection of all closed sets containing the initial lengths. `additiveGraph S` is $`G(S)`$, and for infinite $`S`$, `t S i` is the increasing enumeration of $`T`$ (for finite $`S`$ its values beyond the list are meaningless).

## Theorem 1

**Lean excerpt**

```lean
theorem unique_iff_length_gaps_of_avoidable {S : Set ℕ+} (hS : Avoidable S) :
    HasUniquePartition S ↔
      ∀ a : ℕ, 0 < a → Len S a → ∃ b : ℕ, Len S b ∧ a < b ∧ b ≤ 2 * a
```

This is stronger than the written statement of Theorem 1, which assumes saturation: avoidability is enough. `unique_iff_length_gaps` is the saturated case. For saturated $`S`$, `unique_iff_enumeration_gaps` states the criterion as $`t_{i+1}\le 2t_i`$ for $`i\ge1`$, and `unique_iff_sum_gaps` states it on the closed list of sums: every $`u\ge2`$ in the list is followed by some $`v`$ of the list with $`u\lt v\lt 2u`$. `sums_iff` shows that this list (`Sums S`) is $`T+1`$.

`SaturatedForSums.infinite` proves that every saturated set is infinite, and `avoids_union_one_two` that the sums 1 and 2 impose no condition.

## Theorem 2

- `isComponentMin_iff`: for every $`S`$, a vertex $`n`$ is the least in its component exactly when every $`t\in T`$ with $`t\ge n`$ satisfies $`2n\le t+1`$.
- `isComponentMin_iff_intervals`: for infinite $`S`$, the component minima are the integers with $`t_i\lt n\le\lceil t_{i+1}/2\rceil`$ for some $`i`$.
- `card_components`: for infinite $`S`$, the number of components (possibly infinite) is the sum over $`i`$ of the lengths of these intervals.

**Lean excerpt**

```lean
theorem card_components {S : Set ℕ+} (hS : S.Infinite) :
    (ENat.card (additiveGraph S).ConnectedComponent : ℝ≥0∞) =
      ∑' i, (((t S (i + 1) + 1) / 2 - t S i : ℕ) : ℝ≥0∞)
```

The subtraction is truncated, so each term equals

```math
\max\{0,\lceil (t_{i+1}-2t_i)/2\rceil\}.
```

The count of partitions used in the proof of Theorem 1 is also checked. For avoidable $`S`$, the avoiding colourings that give 1 the first colour represent the unordered partitions; `card_partitions` gives $`2^{k-1}`$ of them when there are finitely many components, $`k`$ in number, and `mk_partitions_of_infinite` gives continuum many when there are infinitely many.

## Theorem 3

`Prof S a h` says that the profile $`h`$ has a derivation at length $`a`$, and `Conflict S` says that two derived profiles of one length differ at some position $`1\le i\le a`$.

**Lean excerpt**

```lean
theorem avoidable_iff_no_conflict (S : Set ℕ+) : Avoidable S ↔ ¬ Conflict S

theorem saturated_iff_conflicts (S : Set ℕ+) :
    SaturatedForSums S ↔
      ¬ Conflict S ∧ ∀ m : ℕ+, 2 < m → m ∉ S → Conflict (insert m S)
```

## The periodic example

Let $`S`$ consist of 1, 2, 6 and the integers $`6j+1`$ with $`j\ge1`$. `avoids_exampleColoring` shows that the colouring repeating $`000111`$ avoids $`S`$, and `saturated_exampleSet` and `hasUniquePartition_exampleSet` show that $`S`$ is saturated with a unique partition.

## Difference from the written argument

The written proof of Theorem 2, and the sufficiency half of Theorem 3, extend words from one closed length to the next. The Lean proof uses the descent described on the [review page](REVIEW.md): while some $`t\in T`$ lies in $`[n,2n-2]`$, reflect $`n`$ to $`t+1-n`$. The terminal position and the accumulated colour difference do not depend on the choices.

## Also proved

- `saturated_iff_maximal`: saturation is equivalent to $`S\cup\{1,2\}`$ being maximal among avoidable sets.
- `Conflict.finite_support` and `len_le_of_bound`: a conflict uses finitely many sums, and no new length exceeds the original maximum.
- `unique_iff_enumeration_gaps_of_infinite`: the enumeration form for every infinite avoidable set.

## Not covered

- The word-level steps of the written proof of Theorem 2: the equivalence between constant component labels and prescribed palindromic prefixes, Fischler's overlap lemma, and the extension of every admissible word with free symbols.
- The forced length-3 prefix example, the descent certificate for the first $`N`$ vertices and the procedural stopping rule after Theorem 3.
- The remarks on the review page: Evans's example, the two finite examples, the deduction from period results and the complexity discussion.
- Attribution, novelty and the statements about earlier literature. No decision procedure for infinite inputs is claimed.
