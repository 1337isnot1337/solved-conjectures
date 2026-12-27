# Lean formalization

Source: [ErdosNathansonSquarefreePartitions.lean](../../lean/Conjectures/ErdosNathansonSquarefreePartitions.lean). All names below are in the namespace `ErdosNathansonSquarefreePartitions`. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`, and no published theorem is taken as a hypothesis.

## Definitions

- `Q` is the set of positive squarefree natural numbers.
- `IsBasis S` says that every sufficiently large natural number is $`x+y`$ with $`x,y\in S`$, allowing $`x=y`$. `IsBasisFor U S` asks this only for the sufficiently large members of $`U`$.
- `r X n` counts the pairs $`x\lt y`$ in $`X`$ with $`x+y=n`$.
- `Reflects X U` is condition (1) of Theorem 2: for every finite $`H\subseteq X`$ there are arbitrarily large $`w\in U`$ with $`w-h\in X`$ for all $`h\in H`$. Subtraction is truncated; when $`X`$ consists of positive integers, $`w-h\in X`$ forces $`h\lt w`$.
- `OscillatingBasis X U A` is the first equivalence of Theorem 1, for bases for $`U`$, over all finite $`F\subseteq A`$ and $`G\subseteq X\setminus A`$. `OscillatingPartition X U A` is both equivalences.

## Main theorems

**Lean excerpt**

```lean
theorem theorem1 :
    ∃ A B : Set ℕ, Disjoint A B ∧ A ∪ B = Q ∧
      ∀ F G : Set ℕ, F ⊆ A → G ⊆ B → F.Finite → G.Finite →
        (IsBasis ((A \ F) ∪ G) ↔ F.ncard ≤ G.ncard) ∧
        (IsBasis ((B \ G) ∪ F) ↔ G.ncard < F.ncard)

theorem theorem2 {X U : Set ℕ} (hX : ∀ x ∈ X, 0 < x) (hU : U.Infinite)
    (hs : Summable fun n : U => (3 / 4 : ℝ) ^ r X n) :
    List.TFAE [Reflects X U, ∃ A ⊆ X, OscillatingBasis X U A,
      ∃ A ⊆ X, OscillatingPartition X U A]
```

`theorem1` answers both questions with exchanges inside $`Q`$. `theorem2` is the criterion for a prescribed set of summands. It does not require the members of $`U`$ to be positive.

## Other statements of the written proof and review

| Statement | Lean name |
| --- | --- |
| The oscillating partition of $`Q`$, with $`B=Q\setminus A`$ | `exists_oscillatingPartition_squarefree` |
| For an oscillating partition, $`B\cup\{a\}`$ with $`a\in A`$ is an oscillating basis relative to $`X`$, and both parts are infinite when $`U`$ is | `adjoin_oscillatingBasis`, `infinite_parts` |
| The converse: that property for every $`a\in A`$, with $`A`$ infinite, gives the strict rule for $`B`$ | `strict_of_adjoin` |
| A nonbasis inside $`Q`$ stays one after adjoining one of $`4,9,18,27`$, so no maximal nonbasis lies in $`Q`$ | `exists_outsider_nonbasis`, `no_maximal_nonbasis` |
| With arbitrary natural additions there is no oscillating nonbasis and no oscillating basis inside $`Q`$ | `no_unrestricted_oscillating_nonbasis`, `no_unrestricted_oscillating_basis` |
| $`r(n)\ge\lvert X\cap[1,n)\rvert-n/2`$ | `two_mul_count_le` |
| $`r(n)\ge(n-37)/72`$ for $`Q`$, and simultaneous reflections in $`Q`$ | `le_r_squarefree`, `reflects_squarefree` |
| Lower density above $`1/2`$ gives a linear lower bound on $`r(n)`$ and the series hypothesis | `linear_of_density`, `summable_of_density` |
| The positive integers in residues $`0,1,2,4`$ modulo $`7`$ have density $`4/7`$, fail reflection and admit no oscillating basis for any infinite $`U`$ | `density_X7`, `not_reflects_X7`, `no_oscillatingBasis_X7` |
| $`0\le r^*(n)-r(n)\le1`$ and $`q^{r(n)}\le(4/3)q^{r^*(n)}`$ with $`q=3/4`$ | `r_le_rStar`, `pow_r_le_rStar` |
| $`r(u_j)\ge c\log j`$ for large $`j`$, with $`c\gt 1/\log(4/3)`$, implies the series hypothesis | `summable_of_log` |
| Under the series hypothesis, independent colouring makes both colours bases for $`U`$ almost surely, even after finite deletions | `ae_random_colouring` |
| Reflecting $`1,2,3`$ into $`Q`$ forces $`4\mid w`$ | `four_dvd_of_reflects` |

In `summable_of_density`, lower density above $`1/2`$ is expressed as: for some $`\delta\gt 1/2`$, all large $`N`$ satisfy $`\lvert X\cap[1,N]\rvert\ge\delta N`$. In `summable_of_log`, $`u_j`$ is `Nat.nth (· ∈ U) (j - 1)`.

## Proof route

The construction follows sections 3 and 4 of the written proof. The sums $`w_i`$, the reserved points and the tests are chosen as there, and independent fair coins colour the remaining pairs and singletons. The estimate $`(3/4)^m`$ for a matching with $`m`$ edges (`coins_good_le`) is proved by counting: replacing a shared coin by two independent coins doubles the number of all colourings and at least doubles the number with no monochromatic edge, which is the comparison used in the written proof. The first Borel–Cantelli lemma is applied to Mathlib's product measure.

## Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `exactly_one_basis` | after every finite exchange exactly one part is a basis |
| `theorem2_nonvacuous` | the hypotheses of Theorem 2 are satisfiable |
| `strict_of_adjoin_of_basis` | the converse with one element moved, assuming a basis |
| `not_isBasis_of_sparse`, `review_complement_not_basis` | why the review's second construction does not give the partition |

## Not covered

- The review's second argument for the basis alone, which adapts Lemmas 3 and 6 of the 1979 squarefree paper. Its conclusion follows from `theorem1`.
- The review's remarks on why the constructions in Theorems 2 and 4 of the 1979 paper do not give the partition.
- Results of Erdős and Nathanson that are cited for context, such as their Theorems 9 to 11 on maximal nonbases.
