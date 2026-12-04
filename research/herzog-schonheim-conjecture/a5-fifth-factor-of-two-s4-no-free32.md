# The remaining S4 configuration must have a free index-32 mask

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the order-96 $`S_4`$ reduction for an $`A_5^k`$ kernel and quotient $`2^5\,3^a5^b`$, the projected geometry must admit an index-32 coset disjoint from all eight universal anchors and the nonuniversal projection $`X`$ of global index 18. This does not require that a part of the partition uses that coset. The reduction is independent of $`a,b,k`$.

The [third-envelope calculation](a5-fifth-factor-of-two-s4-third-envelope.md) leaves three projection signatures $`333011,333111,333311`$, using projection indices $`6,12,24,32,48,96`$ in that order; by the [omitted-48 proof](a5-fifth-factor-of-two-s4-force48.md), index 48 is present. For $`333011`$, there is no residual index-32 mask. In $`333311`$ every such mask meets $`X`$, hence has relative odd quotient index divisible by 3. In both signatures these projections add nothing outside $`6D_4`$, so the remaining reciprocal pool is $`\{4,8,16,32\}\cup6D_4`$ minus $`6\cdot5^j,12\cdot5^j,24\cdot5^j`$ for $`j\ge1`$. Its excess is $`0.0088716108\ldots`$, forcing $`54,72,90,96,108`$ in addition to the earlier anchors.

The checker uses the [same residual coset solver](check_order96_s4_no48.js) with the narrower index pool and all row weights beyond 500 left in the upper bound. Within a fiber it checks two-level coprimality, reciprocal capacity and normal index-3/index-5 splitting of the odd quotient. It searches exactly the anchor placements where no residual index-32 mask avoids $`X`$. If a point outside $`X`$ reachable only by singleton projections exists, the earlier odd-quotient theorem requires the global index-96 part there. Two such points are impossible. When reusing an exhausted geometry it verifies a point bijection preserving both $`X`$ membership and the full index-marked family of masks, not just a color signature or pair counts.

Replay:
```
gap -q -b classify_order96_s4.g | node check_order96_s4_no_free32.js
```

All 19 quotient maps were checked in both projected-index branches. The enumeration reached 263,160 symmetry-filtered anchor placements before the index-32 signature test. It exhausted 320 distinct retained residual geometries in 1,326 search nodes; another 6,151 placements transferred to already exhausted geometries.
Only signature $`333111`$ remains, and no full-scope solution is claimed. No reservation or PR.
