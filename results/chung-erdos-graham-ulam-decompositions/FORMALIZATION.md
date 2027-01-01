# Lean formalization of the common decomposition maxima

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3936) with Claude Sonnet 5.6.

**Status: partial.** Lean proves the lower bounds in the [written theorem](PROOF.md). For $`n\ge20`$ it also proves the upper bound for the whole family through $`n-3+j`$ edges. Here $`j`$ is the largest possible number of components with an odd number of edges in a graph on $`n`$ vertices with $`n-1`$ edges. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/UlamDecompositions.lean), with the parts in [lean/Conjectures/UlamDecompositions](../../lean/Conjectures/UlamDecompositions).

## Main statements

All names are in the namespace `UlamDecompositions`. The sets `commonPieceCounts`, `kGraphMinima` and `fullFamilyMinima` copy the definitions of the [formalization goal](../../integrations/prove2me/missions/chung-erdos-graham-ulam-decompositions).

**Lean excerpt**

```lean
theorem familyValue_mem_kGraphMinima (k : ℕ) (hk : 3 ≤ k) (hn : max 20 k ≤ n) :
    familyValue n ∈ kGraphMinima n k

theorem familyValue_mem_fullFamilyMinima (hn : 20 ≤ n) :
    familyValue n ∈ fullFamilyMinima n

theorem minimum_le_familyValue (hn : 20 ≤ n) {m s : ℕ} (hm : m + 2 ≤ n - 1 + oddMax n)
    {F : Set (SimpleGraph (Fin n))} (hF : F ⊆ graphsWithEdges n m)
    (hs : IsLeast (commonPieceCounts F) s) : s ≤ familyValue n

theorem exists_pair_minimum (hn : 4 ≤ n) :
    ∃ s ∈ kGraphMinima n 2, (2 * n - 1) / 3 ≤ s
```

Here `familyValue n` is $`\lfloor(3n-1-\sqrt{n-1})/4\rfloor`$ and `oddMax n` is $`j`$. The two membership statements quantify over the edge count. Both proofs use $`n-1`$ edges. For fixed $`k`$ the proof requires $`3\le k`$ and $`n\ge\max(20,k)`$. The proof for the full family requires $`n\ge20`$. The lower bound for pairs starts at four vertices.

Section 5 gives the formula for $`j`$. Lean uses that arithmetic expression in `oddMax` and bounds the edges left by a maximum packing of two-edge paths.

## The written proof, step by step

| PROOF.md | Lean name |
|---|---|
| Section 2, star against triangles | `parts_of_star`, `le_card_of_cover`, `exists_pair_minimum` |
| Section 5, the number $`j`$ | `lastGroup`, `oddMax`, `familyValue_eq` |
| Section 5, the three graphs | `exists_oddGraph`, `triple_lower_bound`, `exists_hard_family` |
| Section 5, identity (5) and the bound on odd components | `left_not_joined`, `card_left_le`, `card_left_le_of_le` |
| Section 5, upper bound up to $`n-1`$ edges | `upper_small` |
| Section 6, control of the degrees | `exists_paths_bounded` |
| Section 6, pairs of disjoint edges | `exists_pairs`, `upper_large` |

Where Lean differs from the written text:

- Identity (5) is not proved through spanning trees. Lean takes a largest packing by paths with two edges and shows that no walk joins two of the edges left over. So the leftover edges lie in different components, and the capacity bound is applied to them.
- Lean bounds the leftover edges at $`n-1`$ edges and passes to fewer edges by extending the graph.

## What is not formalized

- The upper bound $`U_2(n)\le\lfloor(2n-1)/3\rfloor`$ of Sections 3 and 4.
- The upper bound $`U(n,m)\le\lfloor(3n-1-\sqrt{n-1})/4\rfloor`$ for $`m\ge n-2+j`$, which is Sections 7 to 9.
- The comparison with the printed estimates in Section 10.
