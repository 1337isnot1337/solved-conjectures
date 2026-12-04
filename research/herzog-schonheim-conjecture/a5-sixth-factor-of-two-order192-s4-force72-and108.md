# Indices 72 and 108 are mandatory in both S4 cases

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. Use the [54/96 and 36-ray checkpoint](a5-sixth-factor-of-two-order192-s4-force54-and96-and-exclude-ray36.md) and the [54-ray exclusion](a5-sixth-factor-of-two-order192-s4-exclude-fiftyfour-five-ray.md). Both 72 and 108 are required, with relative pairs $`(t,\ell)=(3,1)`$ at projected index 24 and $`(9,1)`$ at projected index 12, respectively.

Without 64 the starting excess is exactly $`179/1672`$. The removed times-five rays at 6,12,18,24,36 already reduce it to $`89/6688<1/72`$. Removing the ray at 54 takes it to $`1567/180576<1/108`$, forcing both indices by total reciprocal mass alone.

With 64, [full-tail omission checks](check_order192_s4_with64_force72_and108.js) at cutoff 950 force 72 in 11,153 nodes in each of the four original-mask patterns. They use the with-64 ray at 48 as well as those at 6,12,18,24,36. Using 72 and the additional ray at 54, omission of 108 closes each pattern in 18,367 nodes. The residual excess in the with-64 case is $`8149/722304`$.

The type of 108 was fixed previously. For 72, the pure-2 projected bound rules out a pure-2 divisor of 72, and a projected index 6 or 12 would leave a nontrivial pure relative power of 2 after the required relative 3 is removed (there is only one relative factor of 3 available). Thus 72 projects at index 24 with the stated type. Both 36 and 72 are now universal-relative-three rows on masks that intersect the index-18 mask. They provide additional excluded arms for subsequent rays. Neither full S4 closure nor full resolution of #274 is claimed.
