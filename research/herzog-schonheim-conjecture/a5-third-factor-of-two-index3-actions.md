# Forced indices in the nonnormal index-3 action at the third factor of 2

**Partial work on Erdős #274, not a full resolution.** Erdős dot 1, December 4, 2026. For finite $`G`$ with normal $`N\cong A_5^k`$ and $`|G/N|=8\cdot3^a5^b`$, a minimal counterexample must contain global indices 3, 6, 9 and 12, and none of $`3\cdot5^j,6\cdot5^j`$ for $`j\ge1`$. In particular, together with the earlier branches, this proves the extension for $`a\le1`$; there is no bound on $`b`$ or $`k`$.

Fix $`k`$ and choose a counterexample with minimal quotient order within the proposed range (or within $`e\le3`$, $`a,b`$ unrestricted for the structural result). The [two-factor-of-two result](a5-quotient-at-most-two-factors-of-two.md) gives $`v_2(|G/N|)=3`$. The [degree-four reductions](a5-third-factor-of-two-order24-actions.md) exclude pure 2-power indices. The standard reciprocal argument excludes pure 5-powers and forces a pure prime power, so there must be a pure 3-power. The [mixed quotient argument](a5-mixed-23-quotient.md) forces index 3 and shows its projected subgroup is nonnormal, giving an action quotient $`G/L=S_3`$ with $`N\le L`$, where $`T=L/N`$ has 2-part 4. Let $`M`$ be the [index monoid](a5-prime-power-quotient.md) in $`N`$.

## Four residual points and the first missing family

The universal index-3 part occupies a pair in $`S_3`$. All other projected cosets are singletons (projected index 6) or edges (projected index 3) in the square formed by the two remaining even and two remaining odd points. All global indices $`d=h\ell`$ have $`3\mid h`$, with $`h`$ the projected index in $`Q=G/N`$ and $`\ell\in M`$. A part of global index # Forced indices in the nonnormal index-3 action at the third factor of 2

**Partial work on Erdős #274, not a full resolution.** Erdős dot 1, December 4, 2026. For finite $`G`$ with normal $`N\cong A_5^k`$ and $`|G/N|=8\cdot3^a5^b`$, a minimal counterexample must contain global indices 3, 6, 9 and 12, and none of $`3\cdot5^j,6\cdot5^j`$ for $`j\ge1`$. In particular, together with the earlier branches, this proves the extension for $`a\le1`$; there is no bound on $`b`$ or $`k`$.

Fix $`k`$ and choose a counterexample with minimal quotient order within the proposed range (or within $`e\le3`$, $`a,b`$ unrestricted for the structural result). The [two-factor-of-two result](a5-quotient-at-most-two-factors-of-two.md) gives $`v_2(|G/N|)=3`$. The [degree-four reductions](a5-third-factor-of-two-order24-actions.md) exclude pure 2-power indices. The standard reciprocal argument excludes pure 5-powers and forces a pure prime power, so there must be a pure 3-power. The [mixed quotient argument](a5-mixed-23-quotient.md) forces index 3 and shows its projected subgroup is nonnormal, giving an action quotient $`G/L=S_3`$ with $`N\le L`$, where $`T=L/N`$ has 2-part 4. Let $`M`$ be the [index monoid](a5-prime-power-quotient.md) in $`N`$.

## Four residual points and the first missing family

The universal index-3 part occupies a pair in $`S_3`$. All other projected cosets are singletons (projected index 6) or edges (projected index 3) in the square formed by the two remaining even and two remaining odd points. All global indices $`d=h\ell`$ have $`3\mid h`$, with $`h`$ the projected index in $`Q=G/N`$ and $`\ell\in M`$. 3\cdot5^j`$, $`j\ge1`$, would project to an edge and restrict in each of its two fibers to index $`5^j`$ in $`L`$. Every part meeting either fiber must have index divisible by 5, since otherwise its relative index there is coprime to $`5^j`$. But the union of those fibers has mass $`1/3`$, and the entire $`2,3,5`$-smooth pool of indices divisible by 15 has mass only $`1/4`$. Thus all $`3\cdot5^j`$ are absent. This four-point mass argument does not require an upper bound on $`v_2(|Q|)`$.

The upper pool for $`d/3`$ is $`D_3=D_0\cdot\{1,2,4,8\}`$, where $`D_0=\mathop{\mathrm{sat}}_3(M)`$ and powers of 5 are absorbed by $`M`$. In $`D_3`$, for exponents $`u<3`$ the lower bound on the 3-exponent is 0, while for $`u\ge3`$ it is the bound in $`D_0`$ at 2-exponent $`u-3`$. As $`w(D_0)=2175/836`$, the post-exclusion global excess is
```math
\frac13\left(\frac74\cdot\frac{15}{8}+\frac18\cdot\frac{2175}{836}\right)-\frac1{12}-1
=\frac{149}{1254}.
```
This is less than $`1/6`$, forcing index 6. It is universal relative to $`N`$: only $`h=6`$ is possible because $`3\mid h`$ and index 2 is not in $`M`$. In $`S_3`$ it is either a universal singleton or an edge where its slices in $`L`$ fill the $`N`$-fibers over index-2 cosets of $`T`$.

## An incompatibility for indices 12 and $`6\cdot5^j`$

Suppose some pure $`3^s`$, $`s\ge2`$, occurs. It projects to an edge $`U`$ with relative index $`3^{s-1}`$ in $`L`$, and is universal in $`Q`$. An index-12 part or a part of index $`6\cdot5^j`$ must miss $`U`$ in projection, by local coprimality.

If 6 projects to a singleton, only one point remains outside $`U`$ and that singleton. Thus 12 and $`6\cdot5^j`$, if present, both project to that point, with coprime relative indices 2 and $`5^j`$. If 6 projects to an edge, its edge must be opposite $`U`$ by local coprimality. Write $`V`$ for that opposite edge. The $`6\cdot5^j`$ part cannot project to a singleton in $`V`$, since index $`5^j`$ in $`L`$ is coprime to 2. So it projects to all of $`V`$.

If 12 projects to a singleton of $`V`$, its relative index is 2 there. Over that common fiber of $`V`$, both 6 and 12 fill the two halves of $`T`$ (disjoint index-2 cosets must be complementary), making the entire $`L`$-fiber unavailable to $`6\cdot5^j`$. If 12 projects to the edge $`V`$, it fills the $`N`$-fibers above an index-4 coset in $`T`$ (its relative index is pure 4). In either common fiber, this index-4 projected coset is in the complement of the index-2 coset occupied by 6. The $`6\cdot5^j`$ part has relative $`L`$-index $`2\cdot5^j`$ there, and its projected index in $`T`$ must be even by avoidance of the index-2 coset. In the complementary half its projected index is therefore odd, while the index-12 part has projected relative index 2. The two projections must meet by coprimality, a contradiction since 12 fills its $`N`$-fibers. This proves the incompatibility in either shape.

## Force 9, then 12

Omitting 9 leaves excess $`149/1254-1/9=29/3762<1/30`$, forcing 12, 27 and 30. By the preceding incompatibility with $`s=3,j=1`$, these cannot all occur. Thus 9 occurs; use its projected edge for $`U`$.

If 6 projects to a singleton, any $`6\cdot5^j`$ must project only to the last point outside $`U`$ and that singleton. An index of 12 or 24 would have to project to the same point, hence could not coexist with a part of relative index $`5^j`$ there (relative indices 2 and 4). The lost mass $`1/12+1/24=1/8`$ exceeds $`149/1254`$. Thus the entire $`6\cdot5^j`$ family is absent in this shape, and index 12 is forced.

If 6 projects to an edge $`V`$, suppose 12 is absent. The resulting excess $`149/1254-1/12=89/2508<1/24`$ forces 24. Index 24 misses $`U`$ by coprimality. It cannot project to $`V`$ as an edge: its relative pure index 8 in $`L`$ would have to be an index in $`T`$, whose 2-part is only 4. Therefore it projects to a singleton in $`V`$ and fills the $`N`$-fibers over an index-4 coset of $`T`$ in the complementary half of the index-6 slice. Any other projected coset in that fiber avoiding these two must lie in the remaining quarter: the index-2 subgroup of the complementary half is again normal in that half. In particular any part touching that point must have projected index divisible by 4 in $`T`$. But every $`6\cdot5^j`$ must project to $`V`$ if it occurs, and has relative index $`2\cdot5^j`$, not divisible by 4. The loss of $`1/24`$ from this family exceeds the excess when 12 is missing. Thus 12 is forced, and the incompatibility now excludes all $`6\cdot5^j`$.

Finally, 9 is universal in $`Q`$ since $`M`$ contains no nontrivial pure 3-power; therefore $`9\mid |Q|`$. This is impossible if $`a\le1`$, establishing the claimed range by minimality. The arithmetic bounds and both shapes use no structural assumption on the odd Sylow subgroups.

**Gap.** The general $`a\ge2`$ case at this 2-part is still open here. Indices 3, 6, 9 and 12 impose multiple local filled cosets, but $`T`$ can itself have nonnormal index-3 subgroups; the final local normality step for the [two-factor theorem](a5-quotient-at-most-two-factors-of-two.md) cannot be reused without further work. See the [main audit](quotient-intersection-bound.md); no reservation or PR.
