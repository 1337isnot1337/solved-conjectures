# Index 48 is mandatory in both order-96 S4 branches

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the remaining pure-two $`S_4`$ case with normal $`A_5^k`$ and quotient $`2^5\,3^a5^b`$, index 48 must occur for either projected index of the global index-8 part. This holds for all $`a,b,k`$. The full conjecture is open.

The [first S4 anchor check](a5-fifth-factor-of-two-order96-s4-anchors.md) already forces 48 when the index-8 part projects to index 8 in $`S_4`$. For projected index 4, suppose 48 is absent. The [third-envelope reduction](a5-fifth-factor-of-two-s4-third-envelope.md) leaves mandatory $`4,6,8,12,16,18,24,32,36`$, a global permitted set $`\{4,8,16\}\cup6D_4\cup32D_0`$ minus 48 and the two families $`6\cdot5^j,12\cdot5^j`$, $`j\ge1`$. The reciprocal slack is $`0.0214064992\ldots`$. Every residual index-6 or index-12 projection must meet the index-18 projection, so its relative odd quotient index is a multiple of 3.

The [geometry and packing checker](check_order96_s4_no48.js) enumerates the universal anchors first. It processes every listed order-96 quotient map, including maps with no compatible masks. A prefix is described by the union of the universal masks and the index-18 projection $`X`$, whose local pair is $`(3,1)`$ in every covered fiber. Once the prefix is fixed, the residual necessary problem depends only on the possible projected mask family (each marked with its index) and membership in $`X`$. A permutation of the open points that preserves this marked family transports every later assignment, since all remaining constraints are on per-fiber lists and global numbers. The checker uses a color fingerprint only to propose candidates; it checks exact correspondence of the index-marked masks and $`X`$ membership before reusing a previously exhausted case.

The residual arithmetic tries each relative factorization $`t\ell`$ with $`t`$ odd and $`\ell`$ in the kernel monoid. At a common point, coprimality of both factors forces intersection. The sum of local reciprocal weights cannot exceed one. A local universal coset of index 3 or 5 splits the remaining local terms into the other cosets of its subgroup, because a subgroup of index 3 or 5 in an odd-order group is normal. For 3 the transitive action image is cyclic of order 3. For 5 it is an odd transitive group dividing 120 and divisible by 5; the only possible orders are 5 or 15, and the latter is impossible since every group of order 15 is cyclic and $`S_5`$ has no element of order 15. Recursive normal prime splits are necessary constraints, not sufficient realizability tests.

Rows through 700 are explicit, while **all** permitted reciprocal mass above 700 remains in the upper bound. Thus the search does not restrict the indices of actual parts or the odd-power exponents of the quotient. All comparisons that prune reciprocal mass use integers. Replay:
```
gap -q -b classify_order96_s4.g | node check_order96_s4_no48.js
```

Replay counts: 19 quotient maps, 25,200 symmetry-filtered anchor placements, 230 exhausted residual mask types, 51,382 residual search nodes. There is no surviving relaxation with 48 absent. No reservation or PR.


## Five further groups ruled out with 48 present

The [present-48 checker](check_order96_s4_five_groups.js) applies the same exact arithmetic through 900 with the whole allowed tail retained. It adds the universal index-48 mask, charges the whole omitted family $`24\cdot5^j`$ for $`j\ge1`$, and requires relative odd index divisible by 3 at residual projected index 24 as well as 6 and 12. The permitted excess is approximately 0.0318231659. It tests both index-8 projection branches for each listed group, reusing exhausted mask types only after exact marked isomorphism.

| GAP group ID | Nodes, index 8 projects to 4 | Nodes, index 8 projects to 8 |
|---|---:|---:|
| (96,65) | 0 | 3,469 |
| (96,66) | 5,484 | 0 |
| (96,67) | 0 | 4,904 |
| (96,185) | 26,283 | 0 |
| (96,186) | 124,839 | 0 |

Zero means no mask reaches an uncached residual search, either by the initial anchor test or because every compatible marked geometry has already been ruled out. All five groups are excluded, in addition to the two groups rejected by the first geometry-only reduction. A larger group such as (96,187) still has an unresolved branch; capped searches do not furnish counterexamples. This is not an exclusion of every order-96 group.
