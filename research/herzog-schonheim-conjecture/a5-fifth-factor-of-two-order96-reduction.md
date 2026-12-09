# The remaining pure-two actions at 2-part 32 reduce to order 96

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal reduction for a finite group $`G`$ with normal $`N=A_5^k`$ and smooth quotient $`Q=G/N`$ of 2-part 32, the remaining pure-two degree-four images $`A_4,S_4`$ force indices 6, 8 and 16. Their action kernel in $`Q`$ has a characteristic odd Hall subgroup, refining the action to an order-96 quotient. This works for arbitrary odd parts, and does not yet eliminate those two images.

Take the universal index-4 anchor $`A`$ from the [first actions](a5-fifth-factor-of-two-first-actions.md). Write $`B=G/K`$ for its action image and $`T=K/N`$; $`T`$ has 2-part 8 for $`A_4`$ and 4 for $`S_4`$. As in the [small 3-part theorem](a5-fifth-factor-of-two-three-part-at-most-9.md), no index-2 projection avoids $`A`$, so the global $`2\cdot5^j`$ family is absent. Index 2 is excluded by quotient minimality. Let $`D_j=\mathop{\mathrm{sat}}_3(M)\{2^i:0\le i\le j\}`$ and $`w_j=w(D_j)`$. The unrestricted excess $`W=w_4/2-1/2-1/8-1=0.2141148325\ldots`$ comes from $`2D_4`$ after those exclusions.

## Force 6 and shrink the index envelope

If 6 is absent, $`W-1/6<1/20`$ forces 16,18,20. The only projected index for 18 is 6 with relative index 3, and for 20 it is 4 with relative index 5. Index 16 projects to index 4 or 8 with a pure 2-power relative index. All three relative indices are pairwise coprime, so their projections are pairwise disjoint and avoid $`A`$. The [finite geometry check](check_pure_two_32_force_order96.js) finds no such configuration in either image; it considers both projected options for 16. Thus 6 occurs and is universal over $`B`$ since the only admissible projection index for 6 is 6.

At least one of 8, 16 and 32 is present: if 8 and 16 are absent, $`W-1/8-1/16<1/32`$. Any such pure 2-power part has projected index 4 or 8. The same geometry check shows:
- If its projected index is 8, no index-4 projection can avoid it and the universal anchors.
- If its projected index is 4, every index-4 projection avoiding the anchors meets it. Its own relative index in this case is a nontrivial pure 2-power and it is universal above $`T`$. The other's $`T`$-index must be even to avoid it in a common fiber.

Consequently every other projected index-4 part is in $`8D_2`$ globally: remove a factor 2 from its even $`T`$-index, leaving at most two further factors of two from $`T`$. If the part supplying the pure 2-power anchor itself projects to index 4, its global index is in $`8D_2`$ too. Every projected index-8 part for $`S_4`$ is in $`8D_2`$ using the 2-part of $`T`$. Projected indices 6, 12 and 24 are in $`6D_4`$ in the images in which they exist. This yields
```math
\{4\}\cup6D_4\cup8D_2,\qquad
6D_4\cap8D_2=24D_2,\qquad
w=\tfrac14+w_4/6+w_2/12 .
```
The intersection follows by the exponent inequalities, and $`w-1=0.1516148325\ldots`$.

## Force 8 and 16 by exact packing

The checker branches on omission of 8 or omission of 16, charging its mass against the refined starting envelope. It packs the remaining rows through 450 as in the [small 3-part proof](a5-fifth-factor-of-two-three-part-at-most-9.md), using the actual projected coset masks in $`B`$, a uniform $`T,N`$ index factorization per row, and at each occupied fiber two-level coprimality, exact capacity, and recursive universal index-2 and index-3 splits. Index 6 is mandatory in both branches, and index 8 is mandatory in the second branch since the first is eliminated. The upper envelope retains all allowed reciprocal mass above 450. No bound on either odd exponent is imposed.

| Image | 8 absent | 16 absent |
|---|---:|---:|
| $`S_4`$ | 16 nodes | 2,150 nodes |
| $`A_4`$ | 32 nodes | 795 nodes |

All four searches close. This forces 8 and 16 for all odd parts.

## The normal odd Hall subgroup

For $`S_4`$, if 8 projects to index 4 then its relative index is 2 and gives an index-2 subgroup of $`T`$. If 8 projects to index 8, it fills its fibers; then 16 must project to index 8 since the geometry rules out index-4 projections, so 16 gives an index-2 subgroup of $`T`$. In each case $`T`$ has 2-part 4 and the half subgroup has 2-part 2.

For $`A_4`$, both 8 and 16 project to index 4, so their relative indices are 2 and 4. Their projections intersect by the geometry check. In a common fiber the relative index-4 slice in $`T`$ lies in the complementary coset of the relative index-2 slice, giving an index-2 subgroup of that half subgroup. Here $`T`$ has 2-part 8, so the last subgroup again has 2-part 2.

In each case, the last subgroup of 2-part 2 has a characteristic odd Hall subgroup by the regular-action sign argument. It is characteristic one step up each chain: the preceding step has index 2, the odd Hall subgroup therefore becomes normal, and all odd-order elements lie in it because its quotient is a 2-group. Thus it is characteristic in $`T`$, normal in $`Q`$, and the corresponding quotient has order $`32\cdot3=96`$. This is a smaller packing problem with odd residual quotient; it is not solved by the present computation. The [previous proof](a5-fifth-factor-of-two-odd-hall-closed.md) closes $`V_4,D_8`$, whose Hall reduction had order 32. No reservation or PR.
