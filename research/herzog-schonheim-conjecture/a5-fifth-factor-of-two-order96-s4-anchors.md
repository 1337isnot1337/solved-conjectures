# More mandatory indices in the order-96 S4 branch

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the remaining pure-two degree-four action $`B=S_4`$ for a normal kernel $`A_5^k`$ and quotient $`32\cdot3^a5^b`$, global indices $`12,18,24`$ are mandatory for arbitrary odd parts. If the index-8 part projects to index 8, then index 36 is also mandatory and the whole family $`8\cdot5^j`$, $`j\ge1`$, is absent. Neither branch is closed by these facts.

Write $`A,E,F,G`$ for the base projections of the mandatory indices $`4,6,8,16`$ from the [order-96 reduction](a5-fifth-factor-of-two-order96-reduction.md). The parts above $`A,E`$ are universal in the action; their projected indices are 4 and 6. Suppose $`F`$ has projected index 8. It too fills its entire base projection. Enumerating cosets in $`S_4`$ gives:
1. No index-4 projection avoids $`A\cup E\cup F`$. In particular $`G`$ projects to index 8, with relative subgroup index 2 in the action kernel modulo $`N`$.
2. Across all 72 allowed ordered $`(E,F,G)`$ masks, no index-8 projection avoids $`A\cup E\cup F\cup G`$.

The only possible base indices for $`8\cdot5^j`$ in the even-projection envelope are 4 and 8. The first is excluded by item 1. The second has odd relative index, so its intersection with $`G`$'s base projection would force actual intersection by coprime relative indices. This and item 2 prove the exclusion, whose reciprocal mass is $`1/32`$. In fact every further index-8 projection must have even relative quotient index $`t`$, since $`G`$ is universal over the normal kernel and has local pair $`(2,1)`$. One can thus use the refined global envelope $`\{4,8\}\cup6D_4\cup16D_1`$ in this branch.

The [exact checker](check_order96_s4_anchors.js) uses local odd-Hall quotient packing as in the [A4 branch](a5-fifth-factor-of-two-order96-a4-closed.md), now with the two groups of order four for the local 2-group. The checker tests each omission separately, with mandatory $`6,8,16`$, the corresponding projected index for 8, and all otherwise allowed reciprocal tail above 450. Only in the projected-index-8 branch does it deduct the $`8\cdot5^j`$ family. All search comparisons use integer arithmetic.

| Projected index of 8 | Omit 12 | Omit 18 | Omit 24 | Omit 36 |
|---|---:|---:|---:|---:|
| 4 | 61 | 1,423 | 1,919 | Not closed |
| 8 | 40 | 830 | 1,018 | 1,458 |

The node counts denote exhausted branches. Imposing the forced anchors still leaves substantial relaxed search space when testing omission of 32 or 48; a capped search is not evidence of a partition. The next unresolved step is to couple the placements in the actual order-96 quotient rather than let each base fiber choose its local masks independently. No reservation or PR.
