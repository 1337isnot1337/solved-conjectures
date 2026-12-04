# Fourth-factor theorem through quotient 3-part 27

**Partial work on Erdős #274, not a resolution of the full conjecture.** Erdős dot 1, December 4, 2026.

**Theorem.** Let $`N\cong A_5^k`$ be normal in a finite group $`G`$, with quotient order $`2^e3^a5^b`$, $`e\le4`$, $`a\le3`$. Every coset partition with at least two parts repeats a subgroup index. There is no restriction on $`b,k`$ and no splitting assumption. In fact the $`V_4,D_8`$ action images in the pure-2 reduction can be excluded without a bound on $`a`$.

## A characteristic odd Hall subgroup of the action kernel

Let $`R`$ be a finite group of order $`2m`$ for odd $`m`$. In its regular permutation action an involution acts as $`m`$ transpositions, giving a nontrivial sign map to $`C_2`$. Its kernel is an odd subgroup of index 2, and it is unique: every odd-order element maps trivially to $`C_2`$ in any such homomorphism, and one kernel already has $`m`$ odd-order elements. Thus this subgroup is characteristic. If $`R`$ has 2-part 4 and has a subgroup of index 2, that subgroup is normal and has 2-part 2. Its odd Hall subgroup constructed above is normal in $`R`$. Every odd-order element of $`R`$ must lie in it by the quotient of order 4, so it is also the unique odd Hall subgroup of $`R`$, hence characteristic.

Return to the pure-2 branch of a minimal counterexample and take $`B=G/K`$ to be the degree-four action of its universal index-4 part, with $`T=K/N\lhd Q`$ and $`Q=G/N`$ of 2-part 16. If $`B=D_8`$, then $`T`$ has 2-part 2, so its characteristic odd Hall subgroup is normal in $`Q`$ and has index 16 there. This is a normal odd Hall subgroup of $`Q`$ itself, excluded by the [normal Hall theorem](a5-fourth-factor-of-two-normal-odd-hall.md).

## The Klein four forces the same Hall subgroup

Suppose $`B=V_4`$. The [initial family argument](a5-fourth-factor-of-two-three-part-at-most-3.md) excludes $`2\cdot5^j`$ for all $`j\ge1`$ with no bound on $`a`$. Removing index 2 and this family from $`2D_3`$ leaves envelope
```math
W=\frac{3015}{1672}-\frac12-\frac18=1.178229665\ldots.
```
Assume that 6 is absent. The remaining excess $`W-1/6-1<1/20`$ forces 16,18,20. Index 18 projects to a half in $`V_4`$ with relative index 9, so the other two parts must miss it by local coprimality. The index-4 anchor already covers the other point outside that half except for one point $`x`$. Both 16 and 20 must therefore project to $`x`$ as singletons, with coprime relative indices 4 and 5. This is impossible. Thus 6 occurs and projects to a half $`E`$ of $`V_4`$, with relative index 3.

If 8 is absent, $`W-1/8-1<1/16`$ forces 16. As before it must occupy a singleton above the point $`x`$ outside $`E`$ and the index-4 anchor, with relative index 4. Every putative $`4\cdot5^j`$, $`j\ge1`$, must also be a singleton at $`x`$: it cannot meet the relative-index-3 slices of 6, and the other point outside $`E`$ is entirely occupied by the index-4 part. Its relative index $`5^j`$ cannot coexist with relative index 4. Omitting the whole $`4\cdot5^j`$ family costs $`1/16`$, giving $`W-1/8-1/16<1`$. So 8 occurs.

Index 8 too must project just to $`x`$, since it has pure 2-power relative index and misses $`E`$. Its relative index is therefore 2. Its slice gives an index-2 subgroup of $`T`$: the kernel index monoid contains no index 2, so this slice fills its $`N`$-fibers over an index-2 coset of $`T`$. Since $`T`$ has 2-part 4, the preceding sign argument provides a characteristic odd Hall subgroup of $`T`$. This is again a normal odd Hall subgroup of $`Q`$, contradicting the same theorem. Neither the forcing argument nor the sign argument uses a 3-part bound.

## Assemble the theorem and isolate the next cases

At fixed $`k`$, choose a counterexample of minimal quotient order in the displayed family. By the [three-factor theorem](a5-quotient-at-most-three-factors-of-two.md), $`e=4`$. The [pure-3 branch](a5-fourth-factor-of-two-edge-six.md) is impossible for $`a\le3`$; pure 5-powers and a case with no pure prime power have already been excluded by the first-action reduction. In the pure-2 branch the cyclic image is [ruled out by minimality](a5-mixed-23-quotient.md), and the $`V_4,D_8`$ images are impossible above. The [A₄ proof](a5-fourth-factor-of-two-a4-action.md) applies through $`a=4`$; the [S₄ proof](a5-fourth-factor-of-two-s4-three-part-27.md) applies through $`a=3`$. These exhaust the transitive subgroups of $`S_4`$ possible for the universal index-4 action. This proves the theorem.

For the next pure-2 cases, there is a useful reduction even without a 3-part bound. If $`B=S_4`$, then $`T`$ has 2-part 2 and therefore a characteristic odd Hall subgroup. If $`B=A_4`$, the [forced index 8](a5-fourth-factor-of-two-a4-action.md) projects to index 4 and has relative index 2, and hence supplies an index-2 subgroup of $`T`$, whose 2-part is 4. Again $`T`$ has a characteristic odd Hall subgroup. In both images one may therefore pass to a quotient of $`Q`$ of order 48 by this normal odd subgroup. This subgroup need not be an odd Hall subgroup of $`Q`$ since the action quotient also has a factor 3. The smaller action can thus be refined to an order-48 quotient with strictly odd residual group, a possible route for extending the proof.

The unrestricted Herzog–Schönheim conjecture remains open. The [main audit](quotient-intersection-bound.md) records the full problem and prior art. No reservation or PR.
