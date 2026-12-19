# A higher pure even index forces index 18

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. Consider the last regular order-64 shape: no index 64, two exterior points with no pure local 3-power, and the required [crossing index 288](a5-sixth-factor-of-two-order64-final-exterior-anchors.md). In this branch either every $`2\cdot3^s,\ s\ge2`$, is absent, or **18 is required**. The argument is uniform in the odd exponents.

Assume some $`2\cdot3^s,\ s\ge2`$, occurs. It gives a slice over every point of $`E`$ with $`t=3^s,\ell=1`$; call its affine color the reference. Index 12 is already forced. Row 288 has $`(t,\ell)=(3,6)`$ and two $`E`$-points. At each of these it has normalized factors $`(1,6)`$, hence cannot occupy the reference arm with the pure slice, whose normalized odd index is divisible by 3 and whose kernel index is 1. Its $`E`$-mask is in the opposite arm and avoids the 16 points where that arm is filled by 12. Any universal $`t=3,\ell=1`$ anchor behaves the same way, and all such masks are pairwise disjoint on $`E`$.

The [index-6 times-five ray](a5-sixth-factor-of-two-order64-last-mixed-five-ray.md) is already absent. Also **$`F_{12}`$** holds: a $`12\cdot5^j`$ part has normalized odd factor a 5-power, so cannot use the reference. It must avoid 12, ruling out its $`h=2`$ option. With $`h=4`$ it gives 16 points and its kernel factor is a 5-power; it must avoid both $`E`$-points of 288 as well, by coprimality with $`(1,6)`$. Only 14 points remain.

If 24 occurs, **$`F_{24}`$** holds: a $`24\cdot5^j`$ part must avoid the 24 occupied opposite-arm points of 12 and 24, ruling out $`h<8`$. With $`h=8`$ it needs eight points and its kernel factor is a 5-power; the two $`E`$-points of 288 reduce the availability to six.

If 24 and 48 both occur, **$`F_{48}`$** holds. Here 48 is wholly in $`E`$ (a crossing would give a pure local 3-power at the exterior), so 12,24,48 fill 28 opposite-arm points. Any $`48\cdot5^j`$ part crossing both exterior points has $`h=16`$, $`v_3(t)=1`$, and a kernel 5-power, incompatible at the exterior with the index-192 pair's $`(t,\ell)=(1,6)`$. It cannot use an exterior-only mask or a crossing edge (its maximum projected index is 16). Thus it would be wholly in $`E`$ with at least four points, necessarily using $`h=16`$ and a pure five-power kernel. Again it must avoid the two $`E`$-points of 288, and only two points are usable.

Now if 18 is absent, after $`F_6,F_{12}`$ the excess, including the omission of 18, is at most
```math
 F_--1/24-1/48-1/18=0.01243936\ldots .
```
This forces 24 and 48, whose absence weights are larger, so both $`F_{24}`$ and $`F_{48}`$ apply and debit $`1/96+1/192=1/64`$, larger than the displayed excess. This contradiction proves the assertion. The higher-pure-absent alternative is not closed.
