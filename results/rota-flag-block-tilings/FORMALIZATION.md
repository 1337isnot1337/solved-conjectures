# Lean formalization of the prescribed-block tiling criterion

The Lean module `Conjectures.RotaFlagBlockTilings` (namespace `RotaFlagBlockTilings`) formalizes the three theorems of [PROOF.md](PROOF.md): the universal prescribed-block Hall threshold with its sharpness, the separate-budget criterion with its sharpness, and the flag transfer theorem, which takes the square Rota statement for each nonunit quotient layer as an explicit hypothesis. It contains no `sorry`, custom axiom or `native_decide`. Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/RotaFlagBlockTilings.lean)

## Definitions

Rows form a finite type `α` and columns a finite type `β`, each with $`n`$ elements. The bipartite graph is an arbitrary relation `adj : α → β → Prop`.

- `MissingDegreeLE adj KL KR`: every row misses at most $`K_L`$ columns and every column misses at most $`K_R`$ rows.
- `IsBlockPartition blk s`: every fibre of the labelling `blk : α → ι` has exactly $`s`$ elements. These fibres are the prescribed row blocks.
- `IsPrescribedFactor adj blk s colBlk`: the column labelling `colBlk : β → ι` also has fibres of size $`s`$, and every row with label $`i`$ is adjacent to every column with label $`i`$. Matching blocks by their common label gives the bijection between row blocks and column blocks. Together the blocks form a factor of complete $`K_{s,s}`$ graphs that uses exactly the prescribed row blocks.

Divisibility $`s \mid n`$ is not a separate hypothesis because it follows from `IsBlockPartition`. `exists_isBlockPartition_fin` shows that `Fin n` has such a partition whenever $`s \mid n`$.

## The universal threshold

- `exists_prescribed_factor`: suppose every vertex misses at most $`K`$ opposite adjacencies and the rows are split into any prescribed blocks of size $`s`$. If $`2sK \le n`$, the prescribed factor exists. The case $`K=0`$ is included.
- `not_exists_prescribed_factor`: if $`0 \lt n \lt 2sK`$, then for **every** prescribed partition of the rows into blocks of size $`s`$ there is a graph with all missing degrees at most $`K`$ and no prescribed factor.
- `prescribed_factor_threshold_iff`: for $`0 \lt n`$ and any prescribed partition, the guarantee holds if and only if $`2sK \le n`$.

The hypothesis $`0 \lt n`$ in the sharpness direction is needed and is implicit in the written proof. When $`n=0`$ the empty factor exists, and the written choice $`L=\min(K,n/s)`$ gives $`L=0`$, which does not satisfy $`n \lt 2sL`$.

**Lean excerpt**

```lean
theorem exists_prescribed_factor (n s K : ℕ) (adj : α → β → Prop) (blk : α → ι)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n)
    (hmiss : MissingDegreeLE adj K K) (hblk : IsBlockPartition blk s)
    (hn : 2 * s * K ≤ n) :
    ∃ colBlk : β → ι, IsPrescribedFactor adj blk s colBlk
```

## Separate row and column budgets

Set $`m = n/s`$.

- `exists_prescribed_factor_of_budgets`: if every row misses at most $`K_L`$ columns, every column misses at most $`K_R`$ rows, and $`\min(K_L,m)+\min(K_R,m) \le m`$, then the prescribed factor exists.
- `not_exists_prescribed_factor_of_budgets`: if $`m \lt \min(K_L,m)+\min(K_R,m)`$, then for every prescribed partition there is a graph that meets both budgets and has no prescribed factor.
- `prescribed_factor_budgets_iff`: the two statements combined into one equivalence.

The sufficiency proof is the capacitated Hall argument from the written proof, using Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective`. Each row block is given $`s`$ copies, and the injection obtained from Hall's theorem is a bijection by counting. The sharpness construction is the written one. Choose $`L=\min(K_R,m)`$ row blocks and a set $`Q`$ of $`\min(K_L,m)`$ column labels. In each chosen block, the $`j`$-th row misses the columns $`(q,j)`$ for $`q \in Q`$. A counting argument then shows that no prescribed factor exists. The equal-budget sharpness theorem is derived from this one. The refinement in PROOF.md that makes the missing degrees exactly regular is not formalized.

## Flag transfer

- `flag_grid_schedule` is the combinatorial core. Layers $`j`$ have positive increments $`d_j`$ with sum $`n`$. The nonunit layers are listed once each in a processing order such that $`2 d_j K \le n`$ when layer $`j`$ is processed, where $`K`$ is the sum of the earlier increments. Every nonunit layer has a prescribed row partition into blocks of size $`d_j`$. The theorem assigns a layer to every grid cell so that each row and each column contains exactly $`d_j`$ cells of layer $`j`$. For each nonunit layer, its cells are exactly a $`K_{d_j,d_j}`$-factor on the prescribed row blocks. The proof applies `exists_prescribed_factor` repeatedly, with $`K`$ equal to the exact current missing degree. It then splits the regular remainder into perfect matchings, one per unit layer, using Hall's theorem through `exists_bijective_of_regular`.
- `flag_transfer` is the matroid statement. `M` is a Mathlib `Matroid` with a monotone chain `F 0 ⊆ ⋯ ⊆ F r` of rank zero at the bottom (`M.IsBasis ∅ (F 0)`) and the whole ground set at the top. Its quotient layers are `layerQuot M F j = (M ↾ F (j+1)) ／ F j`. Each of the $`n`$ rows supplies, layer by layer, an injectively indexed base of every quotient layer; this is the layer decomposition of an adapted basis. Suppose each nonunit increment divides $`n`$ and satisfies the resource condition, and suppose `SquareRota` holds for every nonunit quotient layer. Then each row $`a`$ has a bijection `τ a` from the columns to its $`n`$ element occurrences, and every column is an injectively indexed base of `M`. This is Rota's transversal decomposition in the occurrence sense.
- `layered_row_isBase` checks the input format: a row presented layer by layer is an injectively indexed base of `M`.

`SquareRota N d` states that any $`d`$ injectively indexed bases of $`N`$ can be permuted within rows so that every column is again an injectively indexed base. The transfer uses this full square statement for every nonunit layer, which is the version PROOF.md names as sufficient. The version that assumes only the block instances in the prescribed row groups is not formalized separately. The flag sets need not be flats. A ground set of finite rank $`n`$ is not assumed separately, since the bases have $`n`$ elements by construction. The column lifting rests on `lift_isBasis`: a basis of $`X`$ together with a base of $`(M \restriction Y)/X`$ is a basis of $`Y`$.

## Not covered

- The square Rota statement for the quotient layers is a hypothesis. Neither the general Rota basis conjecture nor any arbitrary flag instance is proved.
- The input bases are given in layered form. The derivation of this form from an adapted basis is not formalized.
- PROOF.md also mentions an exactly regular sharpness refinement, the coset template and Zhao's unrestricted tilings. These are not formalized, and the other notes in this result directory are outside the scope of this module.
