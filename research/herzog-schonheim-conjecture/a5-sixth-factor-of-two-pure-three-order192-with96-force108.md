# Force 108 and remove the 81 ray with index 96 present

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. In the last pure-three Hall case at quotient 2-part 64, global 108 is mandatory. This gives the same finer-arm alignment and index-81 ray exclusion as in the earlier 96-absent case.

The [exact omission driver](check_pure_three_order192_with96_force108.js) uses [the exterior dichotomies](a5-sixth-factor-of-two-pure-three-order192-with96-exterior-modes.md), preinstalled 96, the known 54,72,81, the synchronized lower action, and a necessary exterior-cover upper bound. For that bound, each exterior projected point gets the largest usable contribution of each global index among its remaining finite options. Above the cutoff it credits a box of smooth indices using all factorizations in the allowable exterior projected-indices and relative odd layers that are coprime-compatible with the current terms. The complement of the box is overcounted by a sum of geometric 3- and 5-tails over the possible exterior projection classes. In the one-point case, the conditional 192-ray and additional missing-family debits are applied. All global reciprocal mass beyond 1700 is credited separately by the unrestricted upper envelope. The exact node counts for omission of 108, normal then nonnormal at $`U`$, are:

| Exterior after 96 | Normal | Nonnormal |
|---|---:|---:|
| Two fibers, a pure-three point | 918 | 29,787 |
| One fiber, a pure-three point | 315 | 4,508 |
| One fiber, all mixed and forced 864 bridge | 92 | 1,411 |
| One surviving point after 192 (either geometry) | 259 | 5,468 |

For the two-point pure-three cases, the first two rows above used the looser non-debited 192 envelope. A point with a pure-three term may be selected as the first exterior point: translate the exterior order-two coset in the one-fiber case, or interchange the two $`U`$ points and simultaneously the two exterior points in the two-fiber case. Neither operation changes the allowed masks of the relaxation.

As before, 108 projects at 12 with $`(t,\ell)=(9,1)`$ and lies wholly in $`X`$. In the 96-present branch the projected mask of 72 is wholly inside $`X`$ (its edge section would need four exterior points), so 18,36,72 fill the first arm opposite to 27 on 56 positions. Thus 108 has at least eight projected points in the arm of 27; at those points it and 54 fill the finer arm opposite to 81 and are disjoint. Together they fix at least 40 finer-arm choices. This is more than half of $`X`$, so the [same affine-graph and mass argument as without 96](a5-sixth-factor-of-two-pure-three-order192-without96-finer-arms.md) applies. It removes the entire index-$`81\cdot5^j`$ ray and proves $`81\mid t`$ for projected index 3 except global 9,27,81.

It also gives $`27\mid t`$ for projected index 6 except global 18 and 54: the first arm of every such row agrees with 27 throughout its mask, and any row with $`v_3(t)=2`$ would need 32 available projected points in the finer arm opposite to 81. At most 24 remain after the just-established finer-arm anchors. This is still partial progress; the 96-present Hall case remains open.
