# The regular order-64 Hall quotient is excluded

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. The pure-two branches with degree-four image $`V_4,D_8`$ at quotient 2-part 64 are closed, for all odd exponents and all $`k`$, in the normal $`A_5^k`$ family. The [index-64-present shape](a5-sixth-factor-of-two-order64-sole-exterior-closure.md) was already excluded. This note closes the two-point exterior (index 64 absent). It does not address the order-192 Hall quotient or all of the pure-three branch.

## A tighter global count

Use the [regular order-64 envelope](a5-sixth-factor-of-two-order64-first-envelopes.md). Its union of index pools is
```math
 \{4,8,16,32\}\ \cup\ 6D_5\ \cup\ 32D_1,\qquad
 (6D_5)\cap(32D_1)=96D_1 .
```
Debit the absent $`32\cdot5^j,\ j\ge1`$, and index 64, as before. The previous upper bound also counted **32 twice**: it is both a universal anchor and the unit row of $`32D_1`$. Subtracting the duplicate $`1/32`$ is legitimate regardless of where any exterior-only part actually is. Hence the improved excess is
```math
 F'_-=\frac{15}{32}+\frac{w(D_5)}6+\frac{w(D_1)}{48}
       -1-\frac1{128}-\frac1{64}-\frac1{32}
       =\frac{2655}{26752}=0.0992449163\ldots .
```
This is simply a stricter bound than the previous conservative one. All consequences obtained with the old upper bound remain valid.

Index 12 is required (alternatively, omitting it from $`F'_-`$ forces 18 and 24; these together with 6 exclude $`6\cdot5^j`$, whose $`1/24`$ cost exceeds the residual). The [index-6 five-ray $`F_6`$](a5-sixth-factor-of-two-order64-last-mixed-five-ray.md) is absent. Thus at least one higher pure even index $`2\cdot3^s,\ s\ge2`$, is present: omitting the whole family would cost $`1/12>F'_--1/24`$. Both/either exterior pure-three alternatives were [excluded](a5-sixth-factor-of-two-order64-one-exterior-three-impossible.md) in the preceding exterior analysis, and the nonnormal alternative requires such a slice. We may therefore use [the mandatory 288 crossing](a5-sixth-factor-of-two-order64-final-exterior-anchors.md) in the surviving mixed exterior. The [higher-pure forcing argument](a5-sixth-factor-of-two-order64-last-mixed-force18.md) now gives index 18 and omission of the $`12\cdot5^j`$ family $`F_{12}`$. Index 24 follows because the residual $`0.0367449162\ldots`$ is below $`1/24`$. The same argument gives $`F_{24}`$, leaving $`0.0263282496\ldots<1/36`$, so 36 occurs.

## Forced higher rows and contradiction

The initial universal $`E`$-masks of 12 and 24 are disjoint and have respectively 16 and 8 points, all on the arm opposite the whole-half index-18 slice. Index 36 must have $`h=4,t=9,\ell=1`$: its $`h=2`$ option would require $`t=3,\ell=6`$ or the inadmissible $`t=9,\ell=2`$. The first would meet a point of 12 on the reference arm and could not coexist with 18 there. Its 16-point mask therefore meets the 24 points occupied by the two anchors, and at such a meeting it is on the reference arm.

We will use the following $`F_{18}`$ implication from the same geometry. Whenever there is a whole-half pure even row $`2\cdot3^s`$ with $`s\ge3`$, it must be in the 18-reference arm wherever 12 or 24 occurs (there the opposite is full). At a point of the index-36 mask in this union, 36 fills one of the two second-layer arms and the higher pure slice takes the other. A $`18\cdot5^j`$ part would have to meet this point in the reference arm, and avoiding 18 forces $`9\mid t`$. In the unfilled second-layer arm it is coprime in both normalized factors to the higher pure slice; the other arm is full. Hence $`F_{18}`$ follows.

If 48 were absent, the excess $`0.0054949163\ldots`$ would force 54. Applying the preceding implication would debit $`F_{18}`$ at cost $`1/72`$, contradiction. So 48 occurs; it lies wholly in $`E`$ because neither exterior point has pure local 3. The deduction of $`F_{48}`$ from 12,24,48 and the 288 crossing in the [earlier ray argument](a5-sixth-factor-of-two-order64-last-mixed-force18.md) applies, leaving $`0.0211199162\ldots`$. If 54 were absent, the remainder $`0.00260139\ldots`$ would force 162. It gives the same $`F_{18}`$ implication, again a contradiction. Therefore 54 occurs and $`F_{18}`$ is unconditional.

The remaining excess is $`0.0072310273\ldots`$, forcing 72. At this point the third-layer proof is shared with the [sole-exterior closure](a5-sixth-factor-of-two-order64-sole-exterior-closure.md). Explicitly, the masks of 12,24,48 occupy 28 points on the opposite first-layer arm. The [affine color rule](a5-sixth-factor-of-two-order64-arm-geometry.md) puts any other mask of size at least 16 wholly on the first reference arm and a size-eight mask at least halfway there. Thus 36 has 16 reference points, and 72 has $`h=8,t=9,\ell=1`$ with at least four reference points (a smaller $`h`$ would require $`t=3`$ and could not meet 18 there). Their reference portions are disjoint, since both fill second-layer arms while the full-half 54 has to be present in a second-layer arm at every point. The resulting reference union has size at least 20. It cannot admit a $`36\cdot5^j`$ part, which would need at least 16 points wholly in the first reference arm: in one second-layer arm the slice is full and in the other 54 is coprime in both normalized factors. Hence $`F_{36}`$ holds.

After $`F_{36}`$ the excess is only $`23/80256=0.00028658\ldots`$, forcing 108 and 162. As in the sole-exterior proof, 108 cannot have $`h=2,t=9,\ell=6`$, since at the reference union just described it cannot fit beside 54 in the unfilled second-layer arm. It therefore has $`h=4,t=27,\ell=1`$, and its 16-point mask meets that union. At a meeting point, 54 and 108 fill two distinct third-layer arms of the available second-layer arm. The whole-half 162 occupies the remaining one at that point, with normalized factors $`(3,1)`$. A $`54\cdot5^j`$ part must use that same arm and has two normalized five-power factors, impossible. Thus $`F_{54}`$ subtracts $`1/216`$, leaving exactly
```math
 -3137/722304<0.
```
This completes the two-point exterior and hence both regular order-64 Hall branches. The other order-192 and pure-three configurations are not implied by it.
