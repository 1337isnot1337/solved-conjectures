# The saturated-9 order-1152 branch is excluded

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three case at quotient 2-part 128 with 48 absent and odd-radical quotient of order 1152, the projection pattern $`(h_9,h_{27})=(9,9)`$ is impossible in both exterior shapes. The remaining no-48 pattern is $`(3,9)`$. This is not a proof of the full conjecture.

Use the [36 ray exclusion](a5-seventh-factor-of-two-order1152-saturated9-even-anchors.md), the [chart lock and 27/54 ray exclusions](a5-seventh-factor-of-two-order1152-saturated9-chart-lock.md), and the [uniform 48 ray exclusion](a5-seventh-factor-of-two-no48-uniform-five-ray.md). Let $`Y`$ be the projected index-27 chart (128 points in $`B=Q/O`$). All projected-index-9 rows apart from 9 occupy exactly $`Y`$. Thus 27 and 81 give universal odd indices 3 and 9 on all of $`Y`$. The spare global reciprocal mass after these disjoint omissions and the earlier ones is
```math
E_7-\left(\frac1{24}+\frac1{36}+\frac1{48}+\frac1{96}+\frac1{72}+\frac1{48}
+\frac1{192}+\frac1{108}+\frac1{144}+\frac1{216}\right)
=0.0022179027\ldots .
```
It forces 162 and 243; in particular 243 also projects over $`Y`$ with universal odd index 27.

The 162 row is wholly in $`X`$ by its 2-valuation, and projects at 9 or 18. In the first option its relative index is 18; it needs an odd factor of 3 to share the whole 27 chart, but taking 9 there leaves an inadmissible simple index 2. So that option gives odd index 3 and simple index 6. At a point of the projected 54 mask, the universal odd index-three slices of 27 and 54 already fill two normal odd thirds, while 81 is in the last. An odd index-three candidate would fill that last third in projection and collide with 81. Therefore 162 projects at 18, with odd index 9 and simple index one. Its 64-point mask is wholly in $`Y`$: it has at least 40 points there because at most 24 points outside 9 and 27 are not occupied by the universal projected even rows, and any projected coset intersection has size dividing 64.

If the 162 mask meets the 54 mask, choose a common point. If it misses it, it fills the complementary half of $`Y`$ and meets the 108 mask, because 108 has at least eight points in $`Y`$ and none in the 54 mask (else 27, 54 and 108 fill all odd thirds there, leaving no room for 81). At the chosen point 27 and the universal row 54 or 108 fill two odd thirds. The remaining third contains both 81 and 162 with normalized universal odd index 3. Their index-three subgroups in the odd group are normal, and must be the same because distinct normal index-three subgroups multiply to the whole group. Thus they fill two second-layer arms, and 243 inhabits the last, with normalized pure odd index 3 there.

Now $`81\cdot5^j`$ would have projected index 9 and so visit that point. It must enter the last second-layer arm, needing odd-index 3-valuation exactly two (its maximum after extracting the projected factor 9). After normalization both of its factors are pure powers of 5, incompatible with universal 243 of local odd index 3. Hence the whole 81 ray is absent. It costs $`1/324`$, strictly exceeding the spare $`0.0022179027\ldots`$. This contradiction closes the saturated-9 case, without a further finite exhaustion or odd-exponent cap.
