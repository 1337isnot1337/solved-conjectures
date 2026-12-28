# Lean formalization of the orbit counts and the cycle index

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3725) with Claude Opus 5.6.

Theorems 1 and 2, Lemma 1 and the Corollary of the [written proof](PROOF.md) are proved in Lean 4 with Mathlib, for every finite partially ordered set and without assumed theorems. The two known cases of Theorem 1 and the formula for Parker vectors are proved as well. The main file is [WreathCycleIndex.lean](../../lean/Conjectures/WreathCycleIndex.lean), and all names below are in the namespace `WreathCycleIndex`.

## What the definitions model

- `I` is a finite partially ordered set. `G i` is a subgroup of `Equiv.Perm (X i)`, and `X i` is an arbitrary nonempty type, which may be infinite.
- `genWreath G` is the group of all permutations of `∀ i, X i` that are given by a family of arbitrary functions `f i : (∀ j : Set.Ioi i, X j) → G i`. The Lean proof shows that every family gives a permutation, that these permutations form a group, and that different families give different permutations (`familyEquiv`). Permutations act on the left in Lean and on the right in the written proof. `mem_genWreath_of_antichain` and `mem_genWreath_fin_two` show that `genWreath G` is the direct product if no two elements of `I` are comparable, and the wreath product in its imprimitive action for the chain with two elements.
- Partitions of `N` are terms of `Setoid N`, ordered by refinement. The order-preserving maps are the terms of `I →o Setoid N`. `above φ i` is the coarsest common refinement of all `φ j` with `j > i`, and `Blocks φ i B` is the set of blocks of `φ i` inside the block `B` of `above φ i`.
- `Orb G Y` is the set of orbits of `G` on `Y`. Tuples are functions from `N`, and tuples of distinct points are embeddings `N ↪ ∀ i, X i`.
- `tupleOrbits G n` is $`F_n(G)`$ and `fixedOrbits G τ` is $`M_\tau(G)`$, both as cardinals. `tupleCount` and `fixedCount` are the same numbers as natural numbers; they are used for groups that satisfy `IsOligomorphic`, that is, have finitely many orbits on $`X^n`$ for every $`n`$.
- `cyc σ` is the sequence of cycle numbers $`(c_1,c_2,\dots)`$ of a permutation, a finitely supported function on the positive integers. `size m` is $`|m|`$, `z m` is $`z_m`$ and `numFixed G m` is $`M_m(G)`$.
- `cycleIndex H` is the cycle index of a permutation group on a finite set, as a polynomial over the rational numbers. `modifiedCycleIndex G` is the modified cycle index, as a formal power series. It is a sum over orbits of `G` on finite subsets, taken coefficient by coefficient. For an oligomorphic group each coefficient is a finite sum (`finite_support_coeff`), and the choice of representatives does not matter (`cycleIndex_induced_smul`).

## Theorem 1

`card_orbits_tuples` counts the orbits on all tuples and `card_orbits_distinct` those on tuples of distinct points. Both are equations of cardinals and need no condition on the groups. `natCard_orbits_tuples` and `tupleCount_genWreath` are the versions with natural numbers for oligomorphic factors.

**Lean excerpt**

```lean
theorem card_orbits_tuples :
    #(Orb (genWreath G) (N → ∀ i, X i)) =
      lift.{max u v} (∑ φ : I →o Setoid N, ∏ i, ∏ B : Quotient (above φ i),
        tupleOrbits (G i) (Nat.card (Blocks φ i B)))
```

The two known cases are `card_orbits_of_transitive`, where all factors are $`n`$-transitive, and `card_orbits_pairs`, a sum over the antichains of `I` for transitive factors and $`n=2`$.

## Theorem 2

`card_fixed_orbits` counts the orbits on tuples of distinct points that a permutation `τ` of the positions fixes.

**Lean excerpt**

```lean
theorem card_fixed_orbits (τ : Perm N)
    (rep : ∀ (φ : InvariantMaps I τ) (i : I), Cyc (blockPerm φ.2.1 i) → Quotient (above φ.1 i))
    (hrep : ∀ φ i O, Quotient.mk _ (rep φ i O) = O) :
    fixedOrbits (genWreath G) τ =
      lift.{u} (∑ φ : InvariantMaps I τ, ∏ i, ∏ O : Cyc (blockPerm φ.2.1 i),
        fixedOrbits (G i) (inducedPerm φ.2.1 i (rep φ i O)))
```

`InvariantMaps I τ` consists of the order-preserving maps to `τ`-invariant partitions whose coarsest common refinement is the partition into single points. `O` runs over the cycles of `τ` on the blocks of `above φ i`, and `rep` is an arbitrary choice of one block on each cycle. `inducedPerm` is the permutation of the blocks of `φ i` inside this block that is induced by the power of `τ` whose exponent is the length of `O` (`inducedPerm_mk`). `cyc_inducedPerm_eq` shows that another block on the same cycle gives the same cycle numbers. `fixedOrbits_one` is the case of the identity, and `fixedCount_genWreath` is the version with natural numbers for oligomorphic factors.

## Lemma 1 and the Corollary

- `coeff_modifiedCycleIndex` is formula (2): for an oligomorphic group the coefficient of $`s^m`$ in the modified cycle index is $`M_m(G)/z_m`$.
- `cycleIndex_expansion` and `numFixed_eq_deriv` are the two formulas in (3) for a group on a finite set. In the second one, `mixedDeriv m` applies $`\partial/\partial s_k`$ exactly $`m_k`$ times for every $`k`$.
- `modifiedCycleIndex_eq` adds that, for a group on a finite set, the modified cycle index is the cycle index with $`s_k+1`$ in place of $`s_k`$.
- `isOligomorphic_genWreath` shows that a generalised wreath product of oligomorphic groups is oligomorphic, and `coeff_modifiedCycleIndex_genWreath` gives every coefficient of its modified cycle index as a finite sum of products of coefficients for the factors, up to the numbers $`z_m`$.
- `cycleIndex_genWreath_congr` and `modifiedCycleIndex_genWreath_congr` are the Corollary: if the factors `G i` and `H i` have the same (modified) cycle indices for all `i`, then so do the two generalised wreath products over `I`. In the first theorem the sets are finite, and in the second the groups are oligomorphic.

**Lean excerpt**

```lean
theorem cycleIndex_genWreath_congr [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
    {G : ∀ i, Subgroup (Perm (X i))} {H : ∀ i, Subgroup (Perm (Y i))}
    (h : ∀ i, cycleIndex (G i) = cycleIndex (H i)) :
    cycleIndex (genWreath G) = cycleIndex (genWreath H)
```

## Parker vectors

`parker G k` is defined as the average over $`g\in G`$ of the number of points on $`k`$-cycles of $`g`$, for a group on a finite set. `parker_eq_deriv` shows that it is $`k\,\partial Z(G)/\partial s_k`$ at $`s=(1,1,\dots)`$, and `parker_eq_fixedCount` that it is $`M_\tau(G)`$ for a cycle $`\tau`$ of length $`k`$. `parker_genWreath` is the formula in the last remark of the written proof, a sum over families of divisors of $`k`$, for every $`k\ge1`$. `parker_eq_card_cycles` is Parker's lemma: the average is the number of orbits of `G`, acting by conjugation, on the $`k`$-cycles of its elements, which is the usual definition.

## Not covered

- The remark on partially ordered sets without the suborder N, where the known formulas for direct and wreath products can be applied repeatedly, is not formalized. It only places the result among earlier work.

## Files

- [Wreath.lean](../../lean/Conjectures/WreathCycleIndex/Wreath.lean) defines the generalised wreath product.
- [Orbits.lean](../../lean/Conjectures/WreathCycleIndex/Orbits.lean) describes the orbits of tuples of a given type.
- [Cycles.lean](../../lean/Conjectures/WreathCycleIndex/Cycles.lean) contains the counting step for one cycle of blocks.
- [Counting.lean](../../lean/Conjectures/WreathCycleIndex/Counting.lean) proves Theorems 1 and 2.
- [SpecialCases.lean](../../lean/Conjectures/WreathCycleIndex/SpecialCases.lean) proves the two known cases.
- [CycleType.lean](../../lean/Conjectures/WreathCycleIndex/CycleType.lean) contains cycle numbers and conjugate permutations.
- [Induced.lean](../../lean/Conjectures/WreathCycleIndex/Induced.lean) proves formula (2).
- [Expansion.lean](../../lean/Conjectures/WreathCycleIndex/Expansion.lean) proves formula (3).
- [Parker.lean](../../lean/Conjectures/WreathCycleIndex/Parker.lean) treats Parker vectors.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
