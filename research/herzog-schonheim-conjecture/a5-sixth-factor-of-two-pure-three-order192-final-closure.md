# Close the last pure-three order-192 case

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. The order-192 pure-three Hall case with 96 present is impossible. This closes the last remaining case at quotient 2-part 64 for the normal $`A_5^k`$ kernel and smooth quotient, not the unrestricted Herzog–Schönheim conjecture.

By the [preceding odd-arm deductions](a5-sixth-factor-of-two-pure-three-order192-next-arm-and-192.md), 192 is present, only one projected point $`p`$ remains outside $`X`$, and the upper global excess is
```math
 S=\frac{731}{1625184}.
```
A normalized pure three-power occurs at $`p`$, so every row visiting $`p`$ has $`3\mid t`$. Every row meeting $`X`$ also has $`3\mid t`$ from the universal 9 row; these cover the region where any non-anchor row can lie. Since $`S<1/288`$ and 288 lies in the current global pool, 288 is mandatory.

## Close the remaining size-four first arm

The global index 144 has projected index 48 and is universal relative index three. Its four-point mask is now wholly inside $`X`$: an edge leaving $`X`$ would use at least two exterior points, but only $`p`$ remains. Similarly 18,36,72 lie wholly in $`X`$ and fill the first odd arm opposite to 27 on disjoint projected masks. Including 144 these masks use exactly $`32+16+8+4=60`$ positions of $`X`$.

Index 288 has projected index 96 with $`(t,\ell)=(3,1)`$. Projected indices 3,6,12,24 require at least two relative factors of three outside their previously used anchors; a projected index 48 would leave a forbidden pure relative kernel factor 2 after taking the required factor 3 in $`t`$. A projected index larger than 96 does not divide 288. Its two-point mask therefore meets $`X`$, where it fills the opposite first arm at at least one further position. A non-anchor projected-index-48 row now cannot have only one relative factor of three: its size-four mask would have to stay in $`X`$ and fit into at most three remaining opposite-arm points. Thus every such row other than 144 has $`9\mid t`$.

## The impossible index-288 ray

A row of index $`288\cdot5^j`$, $`j\ge1`$, would now have to project at 96, since every smaller allowed projected index outside the known anchors requires two relative factors of 3. Its relative factors are $`t=3\cdot5^r`$, $`\ell=5^{j-r}`$. Its two-point mask meets $`X`$ and, as in the [index-144 ray argument](a5-sixth-factor-of-two-pure-three-order192-exclude-144-ray.md), it lies in a single $`D`$-arm at each of its projected points, including the exterior point if visited. Here $`D`$ is the odd normal index-three subgroup from the index-9 row, and the common right subgroup of the proposed row in the odd layer is contained in $`D`$. Select the whole such $`D`$-coset at each of its two points. The region has mass $`1/288`$, and only 5-divisible rows can visit it by coprimality inside those arms.

No projected-index-3, 6, or 12 row can visit: ordinary rows in these layers lie in the first arm of 27 on their whole masks, as proved earlier, and the anchor rows in the opposite arm are universal and must be avoided. These layers cannot reach a single exterior point. The projected-index-24 and index-48 possibilities need at least two factors of 3 in $`t`$ except their already installed universal-relative-three anchors. Thus the 5-divisible visitors of 2-valuation exactly three have projected index 24 and 3-valuation at least three. They can send at most two of their eight projected points to the chosen region, crediting at most $`1/6912`$. Those of 2-valuation exactly four have projected index at most 48 and likewise 3-valuation at least three; with incidence at most two of four they also give at most $`1/6912`$. For all 2-valuations at least five, remove the factor 3 known to divide $`t`$ (whether in $`X`$ or at $`p`$). The resulting global envelope is $`288D_1`$; its total 5-mass is $`W_5(D_1)/288`$.

The resulting upper bound
```math
 W_5(D_1)/288+2/6912<\frac{3/4}{288}+\frac2{6912}=\frac5{1728}<\frac1{288}
```
cannot cover the chosen region. Thus the entire index-288 times-five ray is omitted, debiting $`1/1152>S`$. This is the final contradiction.
