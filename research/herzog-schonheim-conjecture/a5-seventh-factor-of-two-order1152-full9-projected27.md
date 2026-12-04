# Two five rays when 9 projects fully but 27 does not

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the remaining order-1152 quotient at 128 without 48, suppose the projected indices of 9 and 27 are respectively 3 and 9. Then the 27- and 36-times-five rays are absent. The [uniform 48-ray omission](a5-seventh-factor-of-two-no48-uniform-five-ray.md) also applies.

Write $`X`$ for the 384-point lift of the index-9 edge in $`B=Q/O`$. The 9 row gives a universal odd index-three slice at every one of its points. All other visitors require a factor of three in their relative odd index. Row 27 has a projected 128-point index-three coset $`Y_0`$ in the stabilizer of $`X`$, with universal odd index three at each selected point. The [no-full-row observation](a5-seventh-factor-of-two-order1152-first-arms.md#two-structural-splits-independent-of-full-projection) excludes every later projected-index-3 row.

## The 27 ray

A putative row $`27\cdot5^j`$ therefore projects at 9, onto an index-three coset $`Y`$. It lies entirely in $`X`$, has odd index $`3\cdot5^a`$ and simple index $`5^{j-a}`$, and determines one normal odd third at each point of $`Y`$. These thirds have combined mass $`1/27`$. After normalizing a chosen third, its two local indices are powers of 5. Every other visitor to the chosen thirds must have global index divisible by 5 by coprimality, and odd-layer index divisible by 3 to avoid 9.

Consider the projected index $`h`$ of such a visitor in $`B`$. If it has two factors of 3, then $`d/27\in D_7`$ by extracting the two projected factors and the odd-layer factor. Credit the whole part to the chosen thirds; the normalized mass from this class is at most $`W_5(D_7)`$.

If $`h`$ has only one factor of 3, it is $`3\cdot2^r`$ with $`r\ge1`$ (index 3 is already excluded). Its nonempty slice on $`X`$ is a projected coset of 2-power index, whether wholly on $`X`$ or a bridge. This coset intersects the index-three coset $`Y`$ in exactly one third of its points, by the product formula for coprime indices. Hence the visitor contributes at most $`1/(3d)`$ to the chosen thirds. Normalized to mass one this is $`9/d`$, where $`d/9\in2D_6`$ and is divisible by 5. The already absent 18-times-five family means the normalized integers $`2\cdot5^j`$ must be omitted in this class. Thus its weight is bounded by $`\tfrac12 W_5(D_6)-\tfrac18`$.

The total bound is strictly below $`3/4+3/8-1/8=1`$. The fifth-divisible ray at 27 is impossible.

## The 36 ray

Rows 18 and 36 are wholly in $`X`$ by exterior normalization, and have projected indices 6 and 12 and universal odd index three. Their masks must be disjoint: a nonempty intersection with the 18 half would still be a coset of 2-power index in $`X`$ and so would meet $`Y_0`$. At such a point the two slices and 9 would fill all three odd arms without leaving room for 27. Thus they give a half and a quarter in succession. Row 72 has projected index 24 and universal odd index three, and its nonempty slice on $`X`$ is a 2-power-index projected coset (size 24 or 48). It avoids the previous half and quarter for the same reason, using first the normal index-two half and then the index-two cut inside its complement.

A $`36\cdot5^j`$ row cannot enter the exterior (nonintegral wholly exterior normalization or odd normalization as a bridge). Because it needs one factor of 3 in the odd layer, its projected index is at most 12. Its $`X`$ mask is a coset of 2-power index, of size at least 96. It must avoid each of the first half and quarter just cut: any nonempty intersection would meet $`Y_0`$, where those slices and 27 fill the two arms available after 9. Thus its mask would be exactly the remaining quarter. But 72 occupies a projected subcoset of that quarter of 2-power index in $`X`$, which meets $`Y_0`$. At a common point 72 and 27 fill the available arms instead. This is again impossible.

## Required indices and no bridge at 72

The spare global reciprocal mass after these losses is $`0.0068475323\ldots`$, below $`1/144`$, so 144 is forced. The [exact omission checks](check_pure_three_128_order1152_full9_projected27_anchors.js), through 1450 with the full tail credited, force 162 and 192 in the two-eighths case (3851 and 4156 nodes); both were already forced in the one-quarter case. They also force 216 (1723 and 4793 nodes) and 243 (1540 and 4348 nodes) in the one-quarter and two-eighths shapes respectively.

The [bridge-72 argument](a5-seventh-factor-of-two-order1152-full27-force72-local.md) now transfers. It needs the full odd index-three slice of 9, the absence of the same rays, and the low anchors above, but not the full projection of 27. In particular its executable [rechecks](check_pure_three_128_order1152_full27_bridge72.js) all four cases without assuming universal 54 and with the same counts. Thus 72 is wholly in $`X`$. The masks of 18, 36 and 72 are now successive disjoint half cuts of sizes 192, 96 and 48 by the argument above; the remaining projected first-opposite room is a single coset of order 48.

Index 54 is universal: it cannot project at 3, and after using its mandatory odd factor of 3 the only remaining projected options are 6 with odd index 9 or 18 with odd index 3. Index 108 is wholly in $`X`$ (same exterior size test as before). Its possible non-universal split would have projected index 6 and local pair $`(3,6)`$. If its half-mask met the 18 half, their intersection would meet $`Y_0`$ by coprimality, with no odd arm available after 9, 27 and 18. If it missed the 18 half, it would contain the 36 mask, also meeting $`Y_0`$ where 36 occupies that last arm. Thus 108 is universal as well, with projection 12 (odd index 9) or 36 (odd index 3). These two projection alternatives are not yet eliminated.
