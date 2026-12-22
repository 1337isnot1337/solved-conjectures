# Lean formalization of the Horňák–Woźniak conjectures

[`HornakWozniakAVD.lean`](../../lean/Conjectures/HornakWozniakAVD.lean) proves both conjectures and the [existence theorem](EXISTENCE.md) with no unproved hypothesis. The [written proof](PROOF.md) quotes Theorems 9 and 10 of the source for the reduction to special lists of parts. The Lean proof does not assume them: `pack_of_tests` carries out a reduction of this kind under tests 1, 2 and 5. The two equivalences themselves are not stated in Lean. All names below without a prefix are in the namespace `HornakWozniakAVD`.

## Definitions

- `tree a` is the star-like tree with arm orders $`a_1,\ldots,a_q`$, each counting the central vertex. Its vertices are the centre and $`a_j-1`$ further vertices on arm $`j`$. `order a` is its number of vertices.
- `AVD a` says that for every list $`t`$ of positive integers with sum `order a` there is a finite set of vertex sets that partitions the vertices, whose members are nonempty and induce connected subgraphs, and whose multiset of cardinalities is $`t`$.
- `tests a i` is the conjunction of the five tests of Theorem 12 of the preprint at the index $`i`$, and `Admissible a N` requires it for $`1\le i\le N`$.
- `ThreeTests x N` contains only tests 1, 2 and 5, for arm lengths $`x_j=a_j-1`$ measured in edges.

## Theorems

`admissible_tripods` is the first conjecture. Let $`2\le a\le b\le c`$. If the five tests hold for $`(a,b,c)`$ at every index from 1 to $`a+b-2`$, then the tripod with arm orders $`(a,b,c)`$ is AVD.

**Lean excerpt**

```lean
theorem admissible_tripods (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H : Admissible ![a,b,c] (a+b-2)) :
    AVD ![a,b,c]
```

`admissible_four_arms` is the second conjecture. Let $`2\le a\le b\le c`$. If the five tests hold for $`(a,b,c)`$ and for $`(2,a,b,c)`$ at every index from 1 to $`a+b-2`$, then the tree with arm orders $`(2,a,b,c)`$ is AVD.

**Lean excerpt**

```lean
theorem admissible_four_arms (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H₃ : Admissible ![a,b,c] (a+b-2)) (H₄ : Admissible ![2,a,b,c] (a+b-2)) :
    AVD ![2,a,b,c]
```

`avd_trees_with_prescribed_arm` is the existence theorem. Let $`A\ge1`$ and let $`B`$ be a positive multiple of $`\mathop{\mathrm{lcm}}(1,\ldots,2A+1)`$. The trees with arm lengths $`(A,B,A+B+1)`$ and $`(1,A,B,A+B+1)`$, measured in edges, are both AVD. The Lean statement uses arm orders, which are larger by one.

**Lean excerpt**

```lean
theorem avd_trees_with_prescribed_arm (A B : ℕ) (hA : 1 ≤ A) (hB : 0 < B)
    (hdvd : (Finset.Icc 1 (2*A+1)).lcm id ∣ B) :
    AVD ![A+1,B+1,A+B+1+1] ∧ AVD ![2,A+1,B+1,A+B+1+1]
```

`avd_tripod_of_threeTests` and `avd_four_arms_of_threeTests` give the same conclusions as the two conjectures from tests 1, 2 and 5 alone, in the same index range.

## The reduction

Put the largest part $`M`$ at the centre. The other parts have to be packed in three bins, the regular arms of lengths $`a\le b\le c`$ (measured in edges). Let $`\lambda`$ be 1 for the four-arm tree and 0 for the tripod. For $`\lambda=1`$, a part of size one goes on the one-edge arm and the tripod case handles the rest, so all parts can be assumed longer than $`\lambda`$. The bins then leave $`M-1-\lambda`$ places unused. `pack_of_tests` applies the following steps, each of which turns a packing of the new list into one of the old list.

1. If no other part has size $`M`$ and some part has size $`x\le M-2`$, use $`M-1`$ at the centre and $`x+1`$ in place of $`x`$.
2. If another part has size $`M`$ and there are two parts $`z\le x\le M-2`$ with $`x+z\le M`$, merge these two parts.
3. If another part has size $`M`$ and there are two parts $`z\le x\le M-2`$ with $`x+z\gt M`$, replace the noncentral part $`M`$ and $`x`$ by $`M-1`$ and $`x+1`$.

Step 3 is `Pack.balance`. Take a packing of the new list. If $`M-1`$ and $`x+1`$ are in the same bin, put $`M`$ and $`x`$ there, which have the same sum. If they are in different bins and the bin with $`M-1`$ has a free place, or the bin with $`x+1`$ can take $`M`$ in its place, exchange the sizes directly. Otherwise the third bin has at least $`x`$ free places. According to the bin that contains $`z`$, the parts $`x`$, $`z`$ and $`M`$ can be put back as follows.

- If $`z`$ is with $`M-1`$, put $`M`$ there, $`x`$ in the place of $`x+1`$, and $`z`$ in the third bin.
- If $`z`$ is with $`x+1`$, put $`M`$ in the place of these two, $`x`$ in the third bin, and $`z`$ in the place of $`M-1`$.
- If $`z`$ is in the third bin, put $`M`$ there, $`z`$ in the place of $`x+1`$, and $`x`$ in the place of $`M-1`$.

Steps 1 and 3 keep the number of parts and lower the sum of their squares, and step 2 lowers the number of parts. The process stops at a list whose noncentral parts all have size $`M-1`$ or $`M`$ (`regular_base`), or at one with a single smaller part $`x\le M-2`$, a further part $`M`$, and all remaining parts of size $`M-1`$ or $`M`$. `terminal_pack` treats the second kind.

- For $`M\lt a`$ it uses the result on one smaller extra part (`exceptional_base`).
- If $`M\ge a`$ and a noncentral part has size $`a`$ and is not the small one, this part fills the shortest regular arm. `two_bins` distributes the rest.
- Otherwise all noncentral parts, apart possibly from the small one, are longer than $`a`$. If $`x\le a`$, join $`x`$ to the central part, apply `large_pack`, and put $`x`$ in the shortest regular arm, which is empty. If $`x\gt a`$, apply `large_pack` directly. Under tests 1, 2 and 5, that theorem packs every list whose noncentral parts are all longer than $`a`$, by step 1 and a two-bin form of step 3 (`Pack.balance_large`).

The transfer lemmas were compared with direct search on small arms before they were proved. The Lean proof does not use those computations.

## Modules used

The earlier `Hornak*` modules measure arms in edges and describe a partition by a colouring of the vertices (`Hornak.Partitionable`). `tree_eq_graph` and `avd_of_partitionable` translate this to the definitions above.

| Modules | Content used here |
|---|---|
| [`HornakGraph`](../../lean/Conjectures/HornakGraph.lean), [`HornakSegments`](../../lean/Conjectures/HornakSegments.lean), [`HornakListTiling`](../../lean/Conjectures/HornakListTiling.lean), [`HornakReductionGraph`](../../lean/Conjectures/HornakReductionGraph.lean), [`HornakAssignment`](../../lean/Conjectures/HornakAssignment.lean), [`HornakCoarsen`](../../lean/Conjectures/HornakCoarsen.lean) | An assignment of the noncentral parts to the arms is realized by connected parts of the tree, and every realizable partition has such an assignment with a largest part at the centre |
| [`HornakRegularSource`](../../lean/Conjectures/HornakRegularSource.lean) and the modules on packings and residues that it imports | `regular_partition_from_source5` for two consecutive sizes, and `exceptional_partition_from_source_tests` for one smaller extra part, with or without a one-edge arm |
| [`HornakGroupGraph`](../../lean/Conjectures/HornakGroupGraph.lean), [`HornakSubsetList`](../../lean/Conjectures/HornakSubsetList.lean), [`HornakLargeSource`](../../lean/Conjectures/HornakLargeSource.lean) | Reordering of lists of parts and counting of parts of two sizes |

The remaining `Hornak*` modules contain independent partial results that the final proof does not need. Among them are [`HornakPath`](../../lean/Conjectures/HornakPath.lean) (tripod partitions with a sublist whose sum is the short arm), [`HornakMerge`](../../lean/Conjectures/HornakMerge.lean) and [`HornakSmallBalance`](../../lean/Conjectures/HornakSmallBalance.lean) (merging and the first balancing step stated for the graph), and [`HornakTwoArm`](../../lean/Conjectures/HornakTwoArm.lean) (short arms of length at most two). The theorem `tripod_with_large_part_from_source` of `HornakGroupGraph`, on tripod partitions with a part longer than the short arm, is not needed either.

## Coverage

Both conjectures and the existence theorem are proved in full, for all arm orders in the stated ranges. The following statements of the written notes are not formalized: Theorems 9 and 10 of the source as separate equivalences, that tests 1, 2 and 5 are necessary for AVD, that a four-arm tree is AVD only if the tripod is, and the asymptotic size of the smallest trees in the existence theorem.

The three main theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
