# Alignment of the pure-two masks over A4 at order 192

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. After the closure of the regular order-64 Hall branches, consider the remaining pure-two Hall quotient $`B`$ of order 192 with $`A_4`$ image. Here **all of the pure-two parts of indices 8,16,32, and 64 if present, have the same projected mask in $`A_4`$**. In particular this is a necessary reduction for the whole $`A_4`$ branch; it is not a proof of that branch. The $`S_4`$ case needs a different analysis.

Write $`\pi:B\to A_4`$, whose kernel has order 16. The preimage $`P`$ of the normal $`V_4\lhd A_4`$ is a normal Sylow 2-subgroup of order 64. There are three layers (cosets of $`P`$), each consisting of four original $`A_4`$-fibers of 16 points. Index 4 fills its entire $`A_4`$-mask, one fiber in each layer. The [Hall reduction](a5-sixth-factor-of-two-pure-two-odd-hall.md) forces 6,8,16,32. The part 6 is universal over its two $`A_4`$-fibers in a single layer. Each higher pure 2-power is universal over its projected $`B`$-mask; it projects in $`A_4`$ to an index-4 mask (one fiber per layer) and uses $`16,8,4,2`$ or $`1`$ points per layer for global indices $`4,8,16,32,64`$, respectively.

At the layer containing index 6, the two fibers it fills and the index-4 fiber leave just one original $`A_4`$-fiber for each of 8,16,32 and (if present) 64 to meet. Thus their projected $`A_4`$-masks all share that $`A_4`$ point. Two distinct left cosets of order-three subgroups of $`A_4`$ can intersect in at most one point. Therefore if not all these masks are identical, their common alignment cannot occur in either of the other layers.

A projected $`B`$-mask of index 6 lies in a single layer with size 32, and in order to avoid the universal index-4 anchor it must occupy two whole original $`A_4`$-fibers. Indeed the underlying group has order 32, so its $`A_4`$-projection has order 2 or 4 (order 1 would imply size at most 16). Order 4 would give a mask touching all four fibers in its layer and hence meeting index 4, impossible. Order 2 makes it the full preimage of its two projected points. For a layer to accommodate such a pair of full fibers, all higher pure-2 parts must project there to a common fiber distinct from the index-4 fiber. Thus if the common alignment occurs only in the index-6 layer, **no further projected index-6 mask is available**. That layer's pair is already filled universally by index 6.

For the mass contradiction, a mask with $`B`$-index a pure 2-power meets each of the three layers equally. In the sparse layer with 6 there are at most two free points, or one if 64 occurs. Thus any non-anchor pure-2-projected row has $`B`$-index at least 32, respectively 64, giving pool $`32D_1`$, respectively $`64D_0`$. A mask with $`B`$-index divisible by 3 lies in one layer; its index cannot be 3 because the whole layer meets index 4. All such rows therefore belong to $`6D_5`$. The intersections of these two types of pools are $`96D_1`$ and $`192D_0`$ in the respective cases. Subtracting the duplicate pure anchor (32 or 64), and charging omission of 64 if absent, gives
```math
\begin{aligned}
 F^{A_4}_- &= 15/32+w(D_5)/6+w(D_1)/48-1-1/32-1/64
             =0.1070574\ldots,
 \\ F^{A_4}_+ &= 31/64+w(D_5)/6+w(D_0)/96-1-1/64
             =0.1148699\ldots .
\end{aligned}
```
No omission of a 32- or 64-times-five ray has been assumed.

A row $`6\cdot5^j`$ or $`2\cdot3^s`$ with $`j\ge1,s\ge2`$ has exactly one factor 2. It cannot be cross-layer after the preceding small-footprint bound, and a contained-layer projection must have index at least 6 and $`B`$ has only one factor 3. Thus its projected index can only be 6. If the pure masks were not identical, all these rows would be absent. But their total reciprocal $`1/24+1/12=1/8`$ exceeds **both** mass excesses. Hence the pure masks must be identical, as claimed.

This reduction leaves exactly two potentially usable half masks for the further $`B`$-index-6 rows, one in each nonsparse layer; these are the two full fibers complementary to the aligned pure masks in each such layer. It does not say that indices from both families have to use the same nonsparse layer.
