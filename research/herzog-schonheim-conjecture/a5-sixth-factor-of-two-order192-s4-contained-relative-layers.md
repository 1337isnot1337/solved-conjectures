# Some projected layers are wholly contained in the 18 mask

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. In either order-192 $`S_4`$ case, every projected-index-12 row except the universal 12 is contained in the full projected index-18 mask. With 64 present, every projected-index-24 row except the universal 24 is contained there as well. This refines the earlier assertion that those masks only have to meet the 18 mask.

After the universal 12,24,48 masks, each fiber in the final pair $`R`$ has at most six points free: when 48 lies in $`R`$, there are at most six points in total, and in its allowed exceptional cross shape the residual vectors are $`(2,6)`$ or $`(6,2)`$. See [the projected index-48 geometry](a5-sixth-factor-of-two-order192-s4-force48.md). A projected-index-12 non-anchor already meets the 18 mask. Suppose it also visits $`R`$. It then joins one of the 18 fibers to one of the final fibers, as its image in $`B/P\cong S_3`$ has order at most two. If its original $`S_4`$ index is 12, it uses one original cell in each fiber and all eight points in that cell, impossible in $`R`$. If its original index is 6, it uses two cells of four points each in each fiber. Its original index-6 mask is different from the 18 mask, and their two-point sections at the common fiber are distinct. Both sections avoid the index-4 point there. Thus the new section uses the special cell outside the 18 mask, with room for at most two points after the pure anchors, also impossible. These cases exhaust the original indices, since the original projection of a projected-index-12 mask is of index 3, 6, or 12, and 3 is forbidden.

Thus the size-16 mask of such a row visits only the 18 fibers: the sparse-6 fibers could not accommodate its at least eight points per visited fiber, and $`R`$ is now ruled out. It uses at least four points per original cell, so cannot visit the special cells in the 18 fibers. This is exactly containment in the full 18 mask.

With 64, universal 96 reduces the available capacity of each final fiber to at most three. If 96 lies wholly in $`R`$ the total is at most three; if it crosses outside $`R`$ the resulting vectors are $`(1,3)`$ or $`(3,1)`$, as in the [96 geometry](a5-sixth-factor-of-two-order192-s4-force54-and96-and-exclude-ray36.md). A projected-index-24 mask needs at least four points per visited fiber, so no such non-anchor can enter $`R`$ or the sparse-6 fibers. It uses at least two points per original cell, exceeding the spare one in the special cells. Hence it is again wholly contained in the 18 mask.

## Application: the with-64 index-72 ray forces a type of 216

The [projected-24 exclusion](a5-sixth-factor-of-two-order192-s4-ray72-projected24.md) and relative-nine constraint leave only projected index 12 for a row of index $`72\cdot5^j`$. Thus $`t=3\cdot5^r`$ and $`\ell=2\cdot5^{j-r}`$. Its mask $`F`$ lies in the 18 mask, so choose its $`D`$-arm over every point, a region of mass $`1/36`$. All visitors have $`3\mid t`$, and any 5-free visitor must have even $`\ell`$ by arm coprimality.

The 5-divisible visitors give at most
```math
 W_5(D_4)/36-1/144+1/10032+1/2592+1/1152 .
```
Here the main $`36D_4`$ pool debits the index-36 ray, the high-2 tail for 3-valuation $`a\ge2`$ outside that pool is credited by $`1/10032`$, and 2-valuation one requires 3-valuation at least four by the excluded rays (and has intersection fraction at most one half with $`F`$). Pure-2 visitors at 3-valuation one have 2-valuation at least six and incidence fraction at most one third, giving $`1/1152`$. There is no mixed-projection case of 3-valuation one because the region lies over the 18 mask.

For 5-free visitors, 2-valuation two forces projected index 6, then $`9\mid t`$ and $`3\mid\ell`$ force 3-valuation at least four; their intersection fraction is at most one half, giving $`1/432`$. The remaining indices with 2-valuation at least three and 3-valuation at least three give at most $`1/72`$. The remaining pure-2 projection possibility has 3-valuation two and 2-valuation at least seven (from even $`\ell`$), giving at most $`1/1728`$ with incidence one third.

The total is less than $`1/36+1/216`$. Since the estimate credits $`1/216`$ for 216, that row must meet the region. If its projected index is 6 then the compulsory $`9\mid t`$ would leave a forbidden pure 2 in $`\ell`$, and if it is 24 then the relative factor with even $`\ell`$ is impossible. The only remaining type is projected index 12 with $`(t,\ell)=(3,6)`$. Full exclusion of the 72 ray now reduces to excluding that type of 216.
