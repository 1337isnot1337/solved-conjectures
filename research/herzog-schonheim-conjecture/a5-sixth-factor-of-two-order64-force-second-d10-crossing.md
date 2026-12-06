# A second D10 crossing is unavoidable

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the last regular order-64 mixed exterior, apart from the required index 288, there is **at least one** crossing of both exterior points at a global index $`96\cdot3^j`$ with $`j\ge2`$. In the higher-pure-absent reference configuration this extends the earlier coordinate-link argument without any assumption on index 480 crossing (which is now ruled out).

By the [one-full-weight alternatives](a5-sixth-factor-of-two-order64-one-full-deficits.md) and the [unconditional saturated-ray debit](a5-sixth-factor-of-two-order64-no-extra-five-free.md), the maximum residual exterior excess in any case is
```math
 387/418+1/8-1-1/72-1/88
 =0.02558479\ldots < 1/36 .
```
The omitted exceptional even-crossing rows $`96\cdot3^j,\ j\ge2`$, would cost $`\sum_{j\ge2}1/(6\cdot3^j)=1/36`$. This is disjoint from the prior row debits (the indices have global 2-exponent 5). Such a row can only reach the exterior as a four-point crossing: an exterior pair or crossing edge would have pure local index $`3^{j+1}`$, and a singleton mask cannot have this projected index. The eligible crossing has local index $`2\cdot3^{j+1}`$, hence odd/kernel factors $`(3^j,6)`$ by the monoid inequality.

At each exterior point, the odd support of this second crossing is disjoint from that of 288 by the rigid D10 capacity (either 384 is the additional index-12 pair, or 384 and 768 supply the two separate restrictions). Since 288 uses an entire $`K`$-coset there and the second crossing lies under $`K`$, their $`C_3`$ colors at each exterior point differ.

## Consequence for the full-half index-90 reference

Suppose no $`2\cdot3^s,\ s\ge2`$, occurs and 90 has $`(t,\ell)=(3,15)`$. By the [reference dichotomy](a5-sixth-factor-of-two-order64-last-mixed-reference.md), 36 gives a D10 cylinder through the entire odd support of the reference arm. If 288 or the forced second crossing hits this arm anywhere on $`E`$, its rigid D10 cylinder must use that same $`A_5`$ coordinate, since different-coordinate cylinders in a common odd fiber necessarily meet. Then the coordinate is normal in all of $`G`$: the reference stabilizes it above the index-2 half subgroup $`A\le B`$, the odd-fiber group stabilizes it by the exterior anchor, and a crossing supplies a stabilizing element outside the half subgroup. The global outer action on this factor is trivial on the half subgroup's preimage, by the [inner action argument](a5-sixth-factor-of-two-order64-link-reference-exterior.md).

Otherwise both crossings use the two residual $`E`$-points, in the opposite reference arm. After translating the exterior pair to the subgroup $`U`$ of order 2, both have the same order-4 projected subgroup $`C`$. Their affine color graphs in $`Q/K=C_3\rtimes B`$ agree on the two $`E`$-points but cannot agree on either exterior point. With $`\chi:B\to\{1,-1\}`$ the action character, agreement on both signs would force full agreement. The two points in each coset of $`U`$ therefore have the same sign, and the two cosets have opposite signs. Thus the separated-coordinate alternative requires $`\chi|_U=1`$, in particular the exterior order-six quotient is cyclic. When it is $`S_3`$, the two coordinates necessarily agree. This is a structural reduction, not an exclusion of the remaining cyclic or noncyclic branches.
