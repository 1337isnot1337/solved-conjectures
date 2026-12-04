# Close the odd-source, exterior-singleton-192 branch at order 384

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-two Klein-four order-384 refinement, assume 128 occurs and the factor 3 of index 6 is in the odd radical. Then 192 cannot be an exterior singleton. The placements of 192 that meet the projected half, and other order-384 branches, are not covered.

## Exact global exterior mass

Use the [forced-coordinate and two-track geometry](a5-order384-v4-singleton192-forced-coordinate.md). The order-32 collapse leaves one exterior fiber X. Its finite A4 layer consists of twelve coordinates. After the universal 128 and exterior-singleton 192 anchors, seven coordinates are free: one marked coordinate p and three points in each of two unmarked Klein-four charts. Normalize mass in units of 1/384 so that the seven remaining coordinates require mass 7.

Let $`D_0`$ be the necessary relative lower-index set with exponents $`v_2\le2(v_3+v_5)`$: the odd radical is odd and the simple-power index monoid has this bound. The following table lists the global candidates and their normalized contribution to X:

| Finite index | Singleton domain; weight | Crossing domain; weight |
|---|---|---|
| 4 | $`128D_0;\ 384/d`$ | $`192D_0;\ 192/d`$ |
| 6 | $`192D_0;\ 384/d`$ | $`288D_0;\ 192/d`$ |
| 12 | $`384D_0;\ 384/d`$ | $`576D_0;\ 192/d`$ |

Crossings have a factor 3 in the odd-radical index because 6 is odd-source. The index-four crossing domain is already counted as a possible singleton at the larger weight. All global indices are distinct, so when two domains use the same index only its largest weight can be credited. Indices 128 and 192 are removed, since they are the two existing anchors. This is an upper bound, not an assumption that a possible row can be realized.

The [standalone certificate](check_order384_v4_singleton192_exterior_mass.js) computes the maximum-weight union by exact integers with upward rounding, including a rigorous infinite tail. It enumerates $`v_3,v_5\le9`$ and for the tail drops the 2-adic bound, adds all five weighted domains even if overlapping, and uses total multiplier at most seven. The upper bound on the omitted mass is therefore $`(105/4)(3^{-10}+5^{-10})`$. The displayed bounds have all been rounded upward:

| Additional necessary restriction | Upper bound on remaining coverage |
|---|---:|
| Neither 640 nor 768 visits X | 6.705364 |
| Every index-four singleton visitor has 5 in its lower index | 6.987182 |
| Under the 768 constraint below, no 288 | 6.388698 |
| Under that constraint, no exterior singleton 384 | 6.055365 |
| Under that constraint, no exterior singleton 576 | 6.722031 |
| Under that constraint, no exterior singleton 960 | 6.855365 |

The 384 test removes the label entirely: a crossing 384 is impossible by the pure-dyadic-times-three rule. In the 960 test we retain the index-four crossing possibility, at half the singleton weight. This one finite exception does not affect the tail bound.

## Forced placements and contradiction

Both 640 and 768, **if visiting X**, can appear only as index-four singletons, with lower index 5 and 6 respectively: direct substitution in the table gives no other finite shape (192D0 as an upper bound solely for an index-four crossing also does not contain these labels as admissible crossings at v3=0 or when its residual pure-two-power index is forbidden). For 640, the lower index 5 is pure five. Every other index-four visitor hits the same marked coordinate p, so any index-four visitor with lower index coprime to 5 would meet it. The 6.987182 bound excludes 640. Thus 768 is an actual index-four exterior singleton, and its lower factorization is $`(t,\ell)=(1,6)`$: an odd factor 3 would leave a forbidden pure-two simple-kernel index. Every index-four visitor at p must now have kernel index sharing a factor with 6, hence its lower index has positive 2- or 3-valuation. This is the “768 constraint” in the certificate.

The remaining tests force crossing 288 and singletons 384 and 960 in X. Index 288 has finite index 6 and lower index 3 entirely in the odd radical. Index 960 as a singleton has finite index 6 and lower index 5 (from either lower layer). Each of these two projected two-point masks lies in an unmarked chart, and avoids the 768 track point there: its lower indices are componentwise coprime to $`(1,6)`$, so it cannot share a finite point with 768. Each mask therefore uses both off-track points in its chart. They must use different charts, since their lower indices 3 and 5 are coprime and they otherwise share both points. Together with 768 they now hit all six unmarked coordinates.

Index 384 cannot use finite index 4: its lower index would be 3 entirely in the odd radical, meeting 768 at p by the same coprimality. Its only other choice is a universal finite-index-twelve singleton. It cannot occupy p because the 768 track reaches p, and it cannot occupy any of the six other coordinates because all are hit. Contradiction.

This closes only the specified branch, not the conjecture. The proof uses reciprocal mass with a full tail, not a maximum-index cap. No reservation or PR; independent review pending.

## Corollary for the wider odd-source branch

Index 192 is mandatory whenever 128 occurs and 6 is odd-source, by the [previous full-tail omission certificate](a5-order384-v4-index18-tube-doubling.md#four-conditional-anchors-from-the-exterior-obstruction). It must therefore touch E. The [normal-third residual argument](a5-order384-v4-third-doubling-and-96-ray.md#conditional-exclusion-at-96) now excludes every 96-times-five index in the entire 128-present odd-source order-384 branch, not merely a placement of 192. Further work remains for the two possibilities where 192 projects inside E or crosses to X.
