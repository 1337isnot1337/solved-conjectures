# First additional anchors for the order-576 pure-three quotient

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. In the $`A_4`$ alternative of the [odd-radical reduction](a5-sixth-factor-of-two-pure-three-odd-radical-reduction.md), 54, 72, 81, and 108 are all mandatory. This does not close that alternative.

The exterior is one eighth of a single top $`T`$-fiber, a coset of $`H\le T`$ with $`H/O\cong A_4`$. Index 96 is impossible because it would halve the exterior with an index-two subgroup, absent in $`A_4`$. If another row visits this exterior, its $`T`$-projected coset there is wholly inside the surviving $`H`$-coset: all other points of that top fiber are already occupied by universal 2-power slices. Divide its projected $`T`$-index by eight and decompose the result as $`h\,t`$, where $`h`$ is the actual projected index in $`A_4`$ and $`t`$ the relative index in $`O`$. All possible $`A_4`$ cosets are enumerated on the exterior side. At each exterior projected point the residual group above the simple kernel is odd, so any universal relative index-three subgroup is normal. On the $`U`$ side the previous normal/nonnormal degree-three relaxation is retained, allowing all actual placements regardless of correlation with the exterior masks.

The [54 and 72 check](check_pure_three_order576_force54_and72.js) and the [81 and 108 check](check_pure_three_order576_force81_and108.js) each debit the omitted index and the known absence of 96, then retain the entire permitted tail above 1300. They require the older anchors, including 36, and use the established index-18 times-five ray exclusion. With normal then nonnormal $`T`$ action at the index-9 slices, respectively, the exhaustive counts are:

| Omission | Normal | Nonnormal |
|---|---:|---:|
| 54 | 42 | 113 |
| 72 | 1,038 | 3,577 |
| 81 | 325 | 2,788 |
| 108 | 1,370 | 16,007 |

If 192 is present then it is an exterior singleton with normalized projected index four in $`A_4`$ and is universal on its order-three coset. In that case the $`96\cdot5^j`$ family cannot occur: its normalized residual index is $`2\cdot5^j`$ in the exterior, so it must project to all of $`A_4`$ (there is no index-two projected coset), meeting 192's universal mask. Also 192 excludes all projected index-3 exterior masks, since every order-three coset meets each coset of the normal Klein four. The unconditional index-192 question remains open here.
