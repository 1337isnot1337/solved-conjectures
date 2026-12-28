# Lean formalization: Parker vectors of generalised wreath products

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3720) with Claude Opus 5.6.

The Lean development proves both parts of the [written theorem](PROOF.md), its two lemmas, its consequences and its example. It assumes no published theorem: Parker's lemma is proved, and Cauchy's theorem comes from Mathlib.

Sources, all in the namespace `ParkerVectorsWreath`:

- [Main theorem, consequences and example](../../lean/Conjectures/ParkerVectorsWreath.lean)
- [Parker vector and Parker's formula](../../lean/Conjectures/ParkerVectorsWreath/Parker.lean)
- [The chain product](../../lean/Conjectures/ParkerVectorsWreath/Chains.lean)
- [Generalised wreath products, Lemmas 1 and 2](../../lean/Conjectures/ParkerVectorsWreath/Wreath.lean)

## Definitions

- A permutation group on `X` is a `Subgroup (Equiv.Perm X)`. The index set `I` is a finite partial order, and the sets `X i` are finite and nonempty.
- `cycleThrough g x` is the cycle of `g` through `x`, recorded as its set of points together with the permutation that it induces. A fixed point gives the 1-cycle with one point.
- `cyclesOf G k` is the set of cycles with $`k`$ points that occur in elements of `G`, with the conjugation action of `G`. `parker G k` is the number of orbits, $`P_k(G)`$.
- `Family G` is the type of families of arbitrary functions $`f_i:X_{U(i)}\to G_i`$, where $`U(i)`$ is `Set.Ioi i`. `genWreath G` is the group of all permutations of $`X_I`$ that act as $`x\mapsto(f_i(x_{U(i)})(x_i))_i`$ for some family. `familyEquiv` proves that different families give different permutations.
- `chainProduct κ` is $`\Lambda((k_i))`$: for each prime $`p`$, `chainMax` is the maximum over all chains of the sum of the exponents of $`p`$.
- `chainFormula G k` is $`R_k`$ and `productFormula G k` is $`Q_k`$. Both are sums over all families of positive integers with the given property. `finite_chainFormula` and `finite_productFormula` prove that these sums are finite.

Permutations act on the left in Lean and on the right in the written proof. This reverses products of group elements and changes nothing else.

## Main theorems

**Lean excerpt**

```lean
theorem parker_genWreath (G : ∀ i, Subgroup (Perm (X i))) (k : ℕ) :
    parker (genWreath G) k = chainFormula G k

theorem parker_eq_productFormula_iff (G : ∀ i, Subgroup (Perm (X i))) :
    (∀ k, parker (genWreath G) k = productFormula G k) ↔
      ∀ i j, ¬ i ≤ j → ¬ j ≤ i → Nat.Coprime (Nat.card (G i)) (Nat.card (G j))

theorem parker_independent_iff (G : ∀ i, Subgroup (Perm (X i))) :
    (∀ (P P' : PartialOrder I) (k : ℕ),
        parker (genWreathOver P G) k = parker (genWreathOver P' G) k) ↔
      Pairwise fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j))
```

- `parker_genWreath` is part 1: $`P_k(W)=R_k`$ for every finite partial order and all factors.
- `parker_eq_productFormula_iff` is part 2: $`P_k(W)=Q_k`$ for all $`k`$ if and only if incomparable factors have coprime orders.
- `parker_of_pairwise_coprime` and `parker_independent_of_order` answer Cameron's question. `parker_independent_iff` adds that pairwise coprime orders are also necessary for independence of the partial order.

The statements also allow $`k=0`$, where both sides are 0.

## Other statements of the written proof

| Written statement | Lean theorem |
| --- | --- |
| Parker's formula (1), multiplied by the group order | `card_mul_parker` |
| Lemma 1 | `card_cycleProduct` |
| Lemma 2 | `Family.upLength_insert` |
| Formula (2) | `Family.factorization_upLength` |
| The cycle through a point has length $`\Lambda((\ell_i))`$ | `Family.cycleLength_toPerm` |
| $`\Lambda`$ is the product for a chain | `chainProduct_of_total` |
| $`\Lambda`$ is the least common multiple if no two elements are comparable | `chainProduct_of_antichain` |
| The Parker vector depends only on the order and the Parker vectors of the factors | `parker_genWreath_congr` |
| Without relations, $`W`$ is the direct product in its product action | `mem_genWreath_of_antichain` |
| Without relations, the vector is $`(Q_k)`$ exactly for pairwise coprime orders | `parker_discreteOrder_iff` |
| Chains need no condition, and the order of the factors does not matter | `parker_of_total`, `parker_linearOrder` |
| Entries 1 to 4 for $`C_2\wr C_2`$ and $`C_2\times C_2`$ | `parker_C2_wreath_C2`, `parker_C2_prod_C2` |
| $`(Q_1,Q_2,Q_3,Q_4)=(1,2,0,1)`$ for two factors $`C_2`$ | `productFormula_C2` |

`sum_parker` checks the definition of the Parker vector: its entries add up to the degree of the group.

Lemma 1 is stated by counting. For fixed $`x`$, every property of the family $`(h_i)`$ holds for the same proportion of families $`f`$ as of elements of $`\prod_iG_i`$. This says that the $`h_i`$ are independent and uniform.

## Differences from the written proof

- Lemma 1 is proved with a bijection of the set of families. It replaces the value of $`f_i`$ at $`x_{U(i)}`$ by $`h_i`$.
- For the necessity in part 2, Lean compares $`\sum_kk\,Q_k`$ with $`\sum_kk\,P_k(W)`$ in place of the sums with $`\log k`$.

## Not covered

- The remark that $`W`$ is the iterated wreath product in its imprimitive action if $`I`$ is a chain is not formalized as a comparison with a separate definition of iterated wreath products. For a chain of two elements `mem_genWreath_fin_two` describes the elements of $`W`$ explicitly as those of the wreath product in this action.
- The statements about earlier work, such as which partial orders the formulas of Gewurz reach, are not formalized.

All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
