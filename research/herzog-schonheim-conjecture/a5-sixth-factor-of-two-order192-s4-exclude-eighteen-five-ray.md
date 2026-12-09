# The index-18 times-five ray is absent in the order-192 S4 branch

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. In the order-192 $`S_4`$ branch, neither 64 shape permits any global index $`18\cdot5^j`$ with $`j\ge1`$. This uses the odd Hall group one fiber at a time; no uniform choice of odd arm across the Hall mask is required.

Use the [index-48 reduction](a5-sixth-factor-of-two-order192-s4-force48.md) and write $`d=h\,t\,\ell`$ for projected index in $`B`$, relative index in the odd layer, and simple-power index. The putative row $`18\cdot5^j`$ has $`h=6`$ by divisibility and the pure-2 lower bound. Its $`t`$ is divisible by 3 and its projected mask is exactly the index-18 mask, by the [three-edge and alignment reductions](a5-sixth-factor-of-two-order192-s4-final-pair-of-fibers.md). Thus $`t=3\cdot5^r`$ and $`\ell=5^{j-r}`$.

At each point of that common $`B`$-mask, work in the original fiber there. The index-18 part is universal on the simple-power layer and occupies a single coset of an index-3 subgroup $`D`$ in the odd Hall layer. The subgroup $`D`$ is normal: the transitive degree-three coset action of an odd-order group has image $`C_3`$. All other partition parts at this point have their projected odd coset entirely in one of the two complementary $`D`$-cosets. Indeed it must avoid the index-18 projected coset because that part is universal, and a coset of a subgroup mapping onto the order-three quotient would meet all three arms.

For each point of the common mask select the arm containing the putative row. Let $`E`$ be the union of the full inverse images of these arms. Because there are 32 projected points, each giving one third of its fiber, $`E`$ has mass $`1/18`$. Within any of these selected arms the putative row has relative odd index $`5^r`$ and simple-power index $`5^{j-r}`$. Any row meeting this arm has $`3\mid t`$ from the preceding normality argument, and must have global index divisible by 5: otherwise its relative indices after restricting to the arm are coprime to those of the putative row, so the two parts intersect. This comparison is inside the preimage of $`D`$ over a single $`B`$-point and does not depend on how the selected arms vary.

All contributing rows whose projected indices are divisible by 3 therefore lie in $`18D_5`$ and have 5-divisible global index. The remainder have pure-2 projected indices and lie in $`96D_1`$ (also in the 64-present case, using the weaker lower bound 32). These are the usual envelopes after dividing off the guaranteed 3 from the odd factor $`t`$. Even allowing every visitor's full mass to contribute and double-crediting the overlap of the two pools, their total is at most
```math
  W_5(D_5)/18+W_5(D_1)/96
  < (3/4)(1/18+1/96)=19/384<1/18.
```
This contradicts the mass of $`E`$. The complete ray belongs to the current global pool and can be debited by $`1/72`$.
