# Order-48 actions force a universal index 48

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the remaining pure-2 actions at quotient 2-part 16, index 48 is mandatory and its projection to the order-48 group $`B`$ is a singleton, covering the entire fiber. This holds with no cap on the 3- or 5-part. The branch with this full singleton remains open.

Use the [order-48 reductions](a5-fourth-factor-of-two-order48-actions.md) and [index-16 proof](a5-fourth-factor-of-two-order48-force-index16.md). Indices $`4,6,8,12,16,18,24,36`$ occur, and $`6\cdot5^j`$ is absent for $`j\ge1`$. Every projected index is even, and no index-2 or index-4 projection remains after the initial anchors. After the further universal parts of indices 12 and 16, no index-8 projection remains either, and all index-16 cosets in the residual set intersect pairwise. Consequently the two possible projections of index 48 are index 16 with relative index 3, and index 48 with relative index 1: all other residual divisors yield nontrivial pure 2-power relative indices, impossible over the odd residual group and $`A_5^k`$ kernel.

The full upper mass after the known omissions, less 1, is
```math
F=\frac14+\frac18+\frac{3015}{5016}+\frac{2175}{20064}-\frac1{24}-1
=0.0428129984\ldots .
```
It comes from $`\{4,8\}\cup6D_3\cup16D_0`$, where $`D_j`$ is the usual upper monoid pool of the residual group. Do not remove the anchor 8 when using the smaller projection set for the rest.

**Omission of 48.** This removes $`1/48`$, leaving $`F-1/48`$. The exact checker exhausts this hypothesis using the finite index rows through 600, keeping the bound on the contribution above 600 intact.

**Projection of index 48 to index 16.** This part would have relative index 3. Every other 3-free index $`16r`$ with $`r\in D_0,\ r>1`$, has only projected index 16 available, and its projection intersects that of the index-48 part. The local indices $`r`$ and 3 are coprime, so all these 3-free indices are absent. The reciprocal mass of the 3-free elements of $`D_0`$ including 1 is $`55/38`$ (for a given 5-exponent $`w`$, sum over 2-exponents $`0`$ through $`2w`$). This removes $`17/608`$ in addition to the previously excluded $`6\cdot5^j`$, leaving $`F-17/608<1/72`$, which also forces 60 and 72. The exact checker then contradicts this hypothesis using rows through 350.

The [standalone checker](check_order48_force_index48.js) reconstructs all marked order-48 quotient tables as in the preceding proof. It tests necessary local constraints, including recursive packing after an index-3 slice in the odd residual quotient: that slice occupies one normal arm, so the other relative indices divide by 3 and split across the two remaining arms. Capacity, coprimality and all mass comparisons use exact integers. Each finite row can be omitted unless it is mandatory, or placed in each retained projection. Empty domains eliminate rows and subtract their mass; there is no unaccounted index cutoff. Translating on the left and right by elements of the fixed index-4 subgroup preserves that anchor and permutes all left cosets, and taking orbit representatives under the maps preserving every prior selected projection preserves completeness. This symmetry reduction changes no capacity or index test.

The omission case closed in 2,832 nodes across the four marked $`S_4`$ tables and 28,072 across the 32 $`A_4`$ templates (including duplicates). The index-16 projection case closed in 486 and 5,896 nodes, respectively. Thus the index-48 part is forced to be universal over $`B`$. In the only surviving geometry there must still be an admissible index-16 coset in the residual projection set: otherwise the upper pool loses all of $`16D_0`$ outside its intersection $`48D_0`$ with $`6D_3`$, except for the already used anchor 16. That loss, $`2175/20064-1/16`$, exceeds $`F`$. Closing the residual geometry with the universal index-48 singleton is the next step. No resolution, reservation, or PR.
