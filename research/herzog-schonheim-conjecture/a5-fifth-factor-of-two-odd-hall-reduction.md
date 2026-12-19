# At 2-part 32, both pure-two 2-group images reduce to a normal odd Hall subgroup

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal reduction with normal $`N=A_5^k`$ and smooth quotient $`Q=G/N`$ of 2-part 32, the pure-two images $`B=V_4,D_8`$ force index 16 and a normal odd Hall subgroup in $`Q`$, with no restriction on the odd parts. This is a reduction, not an exclusion of these images at all odd parts.

Use the [four-point action checkpoint](a5-fifth-factor-of-two-three-part-at-most-27.md): $`B=G/K`$, $`T=K/N`$, and indices 4,6,8 occur. The universal index-4 anchor leaves a quarter outside the half $`E`$ projected from index 6. Each slice of index 6 has relative index 3 in $`K`$ and is universal above its $`T`$-projection. Any part meeting $`E`$ must have $`T`$-index divisible by 3. A projection crossing $`E`$ meets each side in half its points (intersection with the normal index-2 subgroup), with equally sized slices. Here $`D_j=\mathop{\mathrm{sat}}_3(M)\{2^i:0\le i\le j\}`$, where $`M`$ is the kernel index monoid. As in the prior [5-mass test](a5-fourth-factor-of-two-singleton-six.md), write
```math
W_5(D_j)=\sum_{\substack{r\in D_j\\5\mid r}}\frac1r
=\frac34+2^{-j}\left(\frac{579}{836}-\frac34\right)<\frac34.
```

## Remove $`8\cdot5^j`$ for all $`j\ge1`$

Index 8 misses $`E`$ by local coprimality. If $`B=V_4`$, it projects to the one outside point and fills a local half there. If $`B=D_8`$, it projects to one outside point and fills the entire fiber, or projects to both outside points with a full half in each. In both one-remaining-point cases the normalized local quotient has 2-part 4. A $`8\cdot5^j`$ part would have to miss $`E`$ and give a pure $`5^j`$ slice in that normalized fiber. Parts meeting the normalized fiber have slice indices in $`D_2`$ as singletons or $`3D_2`$ if they cross into $`E`$; the latter need a projected factor of 3 even after dividing by the half index, if any. For each projection size the slice indices are distinct. The normalized 5-divisible coverage cap is $`(4/3)W_5(D_2)<1`$, contradiction.

In the two remaining half-fibers ($`D_8`$ with index 8 projecting to both), any $`8\cdot5^j`$ part would meet both half-fibers: a singleton would have odd slice index $`5^j`$ before restriction and cannot avoid the filled half. It gives normalized pure $`5^j`$ slices at both points. All parts meeting these half-fibers must then have global index divisible by 5. Those wholly outside $`E`$ project to index 4 or 8 in $`B`$; both require an even $`T`$-index to avoid the filled halves, giving a global pool $`8D_2`$. Those crossing $`E`$ project to index 2 or 4 and require a $`T`$-index divisible by 6 (the factor 2 from the exterior half, the factor 3 from $`E`$), giving a pool $`12D_2`$: after removing 6, the 2-part of $`T`$ supplies at most one more factor of two. A crossing part spends only half its mass outside $`E`$. Hence the total exterior contribution is bounded above by
```math
W_5(D_2)/8+W_5(D_2)/24<1/8.
```
The two normalized exterior halves have total mass $`1/8`$, contradiction. This proves the uniform exclusion of $`8\cdot5^j`$.

## Force 16 without a cap

Suppose 16 is absent. Parts meeting $`E`$ are from the global pool $`6D_4`$ (divide out the projected factor 3, then combine the even projected $`B`$-index with the residual 2-part of $`T`$). The exterior-only parts, together with 8, lie in $`8D_2`$ in all three geometries above. This gives the upper envelope $`\{4\}\cup6D_4\cup8D_2`$, with $`6D_4\cap8D_2=24D_2`$ by the exponent test. Its excess, after dropping 16 and $`8\cdot5^j`$, is
```math
1/4+w(D_4)/6+w(D_2)/12-1-1/16-1/32
=0.0578648325\ldots<1/12 .
```
This forces index 12 and at least one $`2\cdot3^s`$, $`s\ge2`$, since the latter whole family also has weight $`1/12`$.

Every $`2\cdot3^s`$ part and every $`6\cdot5^j`$ part projects to $`E`$: they project to a half and have odd relative indices. Any different half avoiding the anchor must contain the whole exterior quarter, and it cannot avoid the full index-8 fiber or the full half-slices of 8 there. Index 12 must meet $`E`$ (it is not in $`8D_2`$). Its $`T`$-slice where it meets $`E`$ is universal with index 3 or 6, since it needs the projected factor 3 and there are no pure 2-power kernel indices. Together, the index-3 slice of 6 and the index-$`3^s`$ slice of $`2\cdot3^s`$ confine these 3-adic-valuation-one $`T`$-projections to the [opposite domain](a5-third-factor-of-two-fourth-three-factor.md). The slice of 12 is incompatible there with any projected index $`3\cdot5^i`$ from $`6\cdot5^j`$. Thus $`6\cdot5^j`$ is absent under the no-16 hypothesis.

The [exact index-16-omission checker](check_pure_two_32_force16.js) then exhausts the branch with the same local packing method as the [previous proof](a5-fifth-factor-of-two-three-part-at-most-9.md). It uses the looser baseline $`2D_4`$ (does not need the exterior refinement in the computation), deducts index 2, the $`2\cdot5^j,\ 8\cdot5^j,\ 6\cdot5^j`$ families and index 16, and requires index 8. It processes rows through 450 with the full allowed tail still credited and without a 3- or 5-exponent cap. It closes in 59 nodes for $`D_8`$ and 49 for $`V_4`$. Hence 16 occurs.

## Obtain the Hall subgroup

For $`V_4`$, the disjoint universal relative-index-2 and relative-index-4 slices of 8 and 16 fill a half and a half of the complementary half in the same exterior $`T`$-fiber. This supplies a normal index-2 subgroup of $`T`$ and an index-2 subgroup in it. That last subgroup has 2-part 2, so its regular-action sign map has a unique odd Hall kernel, characteristic there. This odd Hall subgroup is also characteristic in the preceding half and then in $`T`$: at each normal index-2 step it becomes normal, and uniqueness follows because all odd-order elements map trivially to the resulting 2-group quotient. For $`D_8`$, if 8 projects to index 4 it already gives an index-2 subgroup of $`T`$; if 8 is universal at a singleton, 16 must project to the other exterior singleton with relative index 2, giving the same subgroup. Here $`T`$ has 2-part 4 and one half step suffices. In both actions the odd Hall subgroup is characteristic in $`T\lhd Q`$. Since $`Q/T`$ is a 2-group, it is also a normal odd Hall subgroup of $`Q`$.

It remains to analyze the order-32 quotient by this odd Hall subgroup; $`A_4,S_4`$ are not covered by this reduction. No reservation or PR.
