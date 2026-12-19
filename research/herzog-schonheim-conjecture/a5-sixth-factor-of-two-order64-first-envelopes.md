# First order-64 Hall envelopes

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. For the $`V_4,D_8`$ branches of the [2-part-64 Hall reduction](a5-sixth-factor-of-two-pure-two-odd-hall.md), the odd Hall quotient $`B`$ is a 2-group of order 64. The following constraints are independent of the odd parts. These branches are not yet closed.

Indices 4,8,16,32 project universally, occupying $`16+8+4+2=30`$ points in the regular quotient. The index-6 part projects to a half $`E`$ of 32 points with universal relative odd index 3 in each fiber. It is the unique available half, because two distinct halves would need at least 48 points and only 34 are available. Pure-2 anchors avoid $`E`$; what remains outside $`E`$ has two points, or one if the universal index 64 is present. A mask crossing $`E`$ uses half its points on each side (intersection with a normal subgroup of index two). Any mask meeting $`E`$ requires a factor 3 in its local odd index.

If 64 is absent, a candidate $`32\cdot5^j`$ misses $`E`$, projects to both outside points and gives pure $`5^j`$ in the two fibers. Every piece there then has index divisible by 5. Exterior-only global indices lie in $`32D_1`$; crossing indices lie in $`48D_1`$ and spend half their mass outside. Thus normalized coverage is impossible, since its global mass is at most $`W_5(D_1)/32+W_5(D_1)/96<1/32`$. If 64 is present, a $`32\cdot5^j`$ projection cannot fit, and $`64\cdot5^j`$ could give only a pure $`5^j`$ at the sole exterior point. Singleton and crossing-edge normalized contributions there are bounded by $`W_5(D_0)`$ and $`W_5(D_0)/3`$, also impossible.

The $`E`$-touching pool is bounded by $`6D_5`$. Its intersections with the exterior pools $`32D_1`$, $`64D_0`$ are $`96D_1`$, $`192D_0`$, respectively. The resulting two excesses, with the appropriate exterior deletions and omission of 64 in the first case, are
```math
\begin{aligned}
F_- &=15/32+w(D_5)/6+w(D_1)/48-1-1/128-1/64
      =0.1304949163\ldots,
\\ F_+ &=31/64+w(D_5)/6+w(D_0)/96-1-1/256
      =0.1265886663\ldots .
\end{aligned}
```

If 12 is absent, each excess minus $`1/12`$ is below $`1/18`$, forcing 18. There is also either 24 or 48, since omitting 24 as well leaves less than $`1/48`$. Each candidate 24 or 48 must touch $`E`$; it gives a universal relative odd index-3 slice there (after dividing out the factor 3, no pure 2-power can occur in the kernel). The 18 part projects to the whole $`E`$ with relative index 9. By the opposite-domain argument with 6 and 18 and that additional index-3 slice, no $`6\cdot5^j`$ piece can occur. The residual excesses with 12 absent are therefore at most $`0.0054949163\ldots`$ and $`0.0015886663\ldots`$.

The [exploratory checker](check_order64_hall_first_relaxation.js) packs only the counts of $`E`$ points and exterior points, and handles the two normal index-3 arms independently at each $`E`$ point. It is a necessary relaxation with the whole tail retained, not an exact realization in a specific group. Capped or surviving relaxed branches are not coset partitions. The exact quotient packing is the next step. No reservation or PR.

A first exact closure: **when 64 is absent, 12 is mandatory**. With 18 required and the 6-times-five family charged as above, the grouped-point test through 550 closes in 26,845 nodes (call `check(false,12,550,[18],[6],150000)`). The 64-present omission is not covered by that count.
