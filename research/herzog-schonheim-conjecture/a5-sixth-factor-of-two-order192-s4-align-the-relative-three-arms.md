# Complete alignment of the index-6 odd arms, and the type of 216

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. Every projected-index-6 row other than global 6 and 18 chooses the same index-three arm as 54 at every point of the 18 mask. Also, 216 if present is projected index 24 with $`(t,\ell)=(9,1)`$. In particular the entire ray $`72\cdot5^j`$, $`j\ge1`$, is excluded with 64 present. Without 64 only projected index 24 remains for that ray.

## Arm alignment

Translate the common projected index-6 mask of 18 and 54 to the subgroup $`H\le B`$ of order 32. In the preimage of $`H`$ in the quotient by the simple-power kernel, write $`O`$ for the odd kernel and $`D`$ for the index-three subgroup of $`O`$ cut out by 18. It is normal in $`O`$ and in that whole preimage: the translated subgroup of 18 normalizes it and surjects onto $`H`$. The quotient by $`D`$ is $`C_3\rtimes H`$, because the subgroup of 18 maps to a complement. A row projecting onto this mask and contained in one $`D`$-arm in every fiber maps to a coset of a complement. In coordinates $`C_3=\mathbb F_3`$, its graph over $`H`$ has form $`a+b\chi(h)`$ where $`\chi:H\to\{\pm1\}`$ is the action. Indeed a complement is the graph of a 1-cocycle, and summing the cocycle over $`H`$ (whose order is invertible modulo 3) makes it a coboundary. Two such graphs agreeing at more than half the points agree everywhere.

Every non-anchor projected-index-6 row belongs to one of the two complementary $`D`$-arms pointwise, as in [the earlier odd-arm argument](a5-sixth-factor-of-two-order192-s4-exclude-eighteen-five-ray.md). On each point of the projected 36 mask (16 points, [all within the 18 mask](a5-sixth-factor-of-two-order192-s4-contained-relative-layers.md)), the relative-three row 36 fills one complementary arm. On every point of the 72 mask within the 18 mask, 72 similarly fills an arm; at least one such point exists. The arms filled by these two rows must be opposite to 54, since 54 itself visits every projected point. Consequently their masks inside the 18 mask cannot intersect. Any other projected-index-6 row must agree with 54 on all those at least 17 points, and hence everywhere.

## Type of 216

The candidate $`216`$ of projected index 12 and relative $`(t,\ell)=(3,6)`$ is impossible. Its size-16 mask is inside the 18 mask. At each point it must use the arm opposite to 54, since the restriction of its odd index is 1 on a $`D`$-arm and 54 is universal there on a relative index-three coset. The universal-relative rows 36 and 72 also use the opposite arm whenever inside the 18 mask. Thus 216's mask must be disjoint from the mask of 36, filling the other 16 of the 32 projected points. This leaves no projected point inside the 18 mask for 72, a contradiction. Divisibility and the relative-nine condition leave only the projected-index-24 type, $`(t,\ell)=(9,1)`$, for 216: projected index 6 would leave pure relative kernel index 4, and the other projected index-12 option would leave pure relative kernel index 2.

## Application to the index-72 ray

With 64, the [previous mass argument](a5-sixth-factor-of-two-order192-s4-contained-relative-layers.md) reduced the ray to requiring exactly the now-forbidden 216 type. Hence the whole ray is removed at cost $`1/288`$.

Without 64, a proposed projected-index-12 row in that ray has a mask wholly in the 18 mask and relative $`t=3\cdot5^r`$, $`\ell=2\cdot5^s`$. It must use the opposite arm to 54 at each point, by the same normalized coprimality, so no projected-index-6 row can meet its selected arm region. In the [previous 72-ray bound](a5-sixth-factor-of-two-order192-s4-contained-relative-layers.md), remove both the terms $`1/2592`$ and $`1/432`$ (the projected-index-6 visitors). The pure-2 projected terms $`1/1152`$ and $`1/1728`$ become $`1/576`$ and $`1/864`$ respectively because the pure projected lower bound is now 32. The impossible even-kernel 216 removes $`1/216`$ from the 5-free mass. The resulting estimate is
```math
 W_5(D_4)/36-1/144+1/10032+1/576+1/72+1/864-1/216<1/36.
```
This excludes projected index 12 without 64 as well. The relative-nine restriction already excludes projected index 6; only projected index 24 remains in the 64-absent ray.
