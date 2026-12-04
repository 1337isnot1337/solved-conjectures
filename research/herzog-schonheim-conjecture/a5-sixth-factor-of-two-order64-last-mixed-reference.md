# The mixed whole-half reference has two explicit shapes

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. Continue the [last order-64 case with no higher pure even index](a5-sixth-factor-of-two-order64-last-mixed-five-ray.md). All $`2\cdot3^s,\ s\ge2`$, are assumed absent. The opposite arm to the index-90 reference is filled on 30 points of $`E`$; the [affine color lemma](a5-sixth-factor-of-two-order64-arm-geometry.md) makes every other mask with at least eight $`E`$-points align entirely with that reference. Here are two algebraically distinct configurations of the large masks. Neither is yet excluded.

The whole-half index 90 has $`h=2`$ and precisely one of $`(t,\ell)=(3,15),(9,5),(45,1)`$. These are all factorizations of local index 45 with $`3\mid t`$ and $`\ell`$ in the kernel monoid. In the following, disjointness in the reference compares normalized odd factors $`t/3`$ together with kernel factors.

## If 90 has $`t=3,\ell=15`$

- 36 is wholly in $`E`$, and has $`h=2,t=3,\ell=6`$. Its other option, $`h=4,t=9,\ell=1`$, would meet the full-half reference 90 with coprime factors $`(3,1),(1,15)`$.
- 60 has $`h=2,t=3,\ell=10`$. Its two $`h=4`$ options ($`t=3,\ell=5`$ or $`t=15,\ell=1`$) would meet 36 with coprime normalized factors.
- 108 has $`h=2,t=9,\ell=6`$. Its $`h=4`$ option $`t=27,\ell=1`$ would meet 90 with coprime normalized factors. At $`h=2`$, the only viable factorization of relative index 54 gives the stated factors.

The projected $`Q`$-cosets of 36,60,90 are identical: they all lie over the common graph of the reference in $`P/K`$, with subgroup odd intersection $`K`$ since $`t=3`$. Let its preimage in $`G`$ be a left coset of $`G_1`$ (index 6 in $`G`$). On it 36 and 60 have relative indices 6 and 10, and their subgroup images project onto the entire relevant quotient of $`G_1`$ by $`N`$. Thus, exactly as for the [two exterior pair anchors](a5-sixth-factor-of-two-order64-exterior-pair-splitting.md), the two kernels restrict one common $`A_5`$ coordinate, and $`G_1`$ fixes it. The outer action of $`G_1`$ on it is impossible by the same $`F_{20}`$, $`S_3\times C_2`$ product argument in $`S_5`$. If $`N''`$ is the product of the other coordinates, then $`G_1/N''\cong A_5\times(G_1/N)`$. The relative index-15 cylinder from 90 is also a product in this quotient: its $`V_4`$ cannot enlarge to $`A_4`$ because every $`A_4`$ coset meets the universal $`D_{10}`$ coset. In particular this case has three fixed low-index cylinders throughout the reference region. It does not require the exterior's distinguished coordinate to be the same.

## If 90 has $`t=9,\ell=5`$ or $`t=45,\ell=1`$

Index 36 must be $`h=4,t=9,\ell=1`$: the all-$`E`$ option $`t=3,\ell=6`$ has coprime normalized factors against 90. Write $`V`$ for its 16-point mask. The all-$`E`$ shape of 60 would have normalized factors $`(1,10)`$, so cannot meet 36. Consequently 60 has $`h=4`$ with $`t=3,\ell=5`$ or $`t=15,\ell=1`$. Both have coprime normalized factors against 36 at a common reference point, so its 16-point mask is exactly $`W=E\setminus V`$.

Index 72 has $`h=8,t=9,\ell=1`$: the larger-mask options have normalized odd index 1 and kernel index 6 or 12, coprime in both factors against 90. The eight-point mask of 72 is wholly in $`V`$ since its normalized factors cannot meet those of 60 on $`W`$. For 108, the only $`h=2`$ option $`t=9,\ell=6`$ also cannot meet 60 on $`W`$; hence $`h=4,t=27,\ell=1`$, and this 16-point mask is exactly $`V`$ by the same coprimality. Thus the half $`V`$ carries the 36 and 108 universal odd slices throughout, whereas $`W`$ carries the other fixed index-60 slice. This is an exact mask synchronization, not just a grouped point count.
