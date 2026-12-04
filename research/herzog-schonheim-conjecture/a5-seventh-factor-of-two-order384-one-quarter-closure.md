# The one-quarter exterior is excluded in the order-384 quotient

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three normal $`A_5^k`$ smooth-quotient case at quotient 2-part 128, with 48 omitted and finite odd-radical quotient of order 384, the one-quarter exterior is impossible. This leaves the two-eighths exterior at order 384 and order 1152. It is not a solution of the full conjecture.

Use the [order-384 reductions](a5-seventh-factor-of-two-no48-odd-radical.md), including absence of the rays based at 27, 54 and 81. The [exact omission driver](check_pure_three_128_order384_fourth_anchors.js) forces 216, 240, 243, 288, 324, 384 and 432, in 251, 5427, 4079, 4629, 4347, 5169 and 5196 nodes, respectively, through 1330. It retains the whole eligible infinite tail. Only 216, 240, 288 and 384 are needed below. Its additional mask conditions are the universally projected rows 54 and 108 and the common first lower mask for every pure power from 27 onward, proved in the preceding checkpoint.

## Five-free rows have just one possible exterior point

Write $`B=Q/O`$, let $`X`$ be the 128-point lift of the index-9 edge, and let $`Z`$ be the stabilizer of the exterior coset. The exterior projection has 16 points in $`B`$, corresponding to $`Z/O`$. Index 240 is wholly exterior: it has only one factor of 3 and cannot touch $`X`$. Its normalized exterior index is 10, and its projected quotient factor is even because of the universal normalized index-four row 96. In the 2-group $`Z/O`$ this makes the index-240 mask a half, say $`P`$, with at each projected point relative odd and simple factors $`(1,5)`$ or $`(5,1)`$. Every row meeting $`P`$ has global index divisible by 5 by two-layer coprimality.

The rows 96, 192 and 384 are wholly exterior and universal; their projections occupy four, two and one points in the complement of $`P`$, respectively. Only one exterior point outside $`P`$ remains. A 5-free visitor to the exterior therefore has projected index 16 in $`Z/O`$. Its normalized whole-exterior index must be divisible by 16, whether it is a wholly exterior row with normalized index $`d/24`$, or a bridge with normalized index $`d/12`$. In particular 72, 144, 216 and 288 are all wholly in $`X`$, since neither of their two normalized possibilities is a multiple of 16.

## Three absent rays finish the reciprocal budget

In $`X`$, each relative odd index has a factor of 3 to avoid the universal 9 slice. Thus the projected indices of 18, 36, 72, 144 and 288 are respectively 6, 12, 24, 48 and 96, all with relative pair $`(3,1)`$. These masks are disjoint since they fill the first arm opposite the ubiquitous 27 slice; their sizes sum to $`64+32+16+8+4=124`$. Write $`R`$ for their union.

**Ray based at 36.** A row $`36\cdot5^j`$, $`j\ge1`$, cannot lie wholly exterior (nonintegral normalization) or bridge (odd index in the exterior, incompatible with 96). In $`X`$ its mask has at least 32 points, so it hits $`R`$. Its local projected odd index has 3-valuation one, and it must use the reference arm there. In that arm it meets 27 by coprimality after dividing by 3. Thus the ray is absent.

**Ray based at 72.** Such a row cannot be wholly exterior (odd normalization). Whether wholly in $`X`$ or bridging, its size inside $`X`$ is at least eight: its projected index in $`B`$ is at most 24, and a bridge spends half its mask in $`X`$. It therefore hits $`R`$ and conflicts with 27 for the same reason.

**Ray based at 108.** First 216 is projected index 24 with relative pair $`(9,1)`$: a smaller projection either leaves a forbidden pure 2-power simple index after taking $`9`$ in the odd layer, or has only one factor of 3 there. The latter is impossible wherever its mask hits $`R`$, for the reason above. The universal 54, 108 and 216 masks now agree throughout with the first reference arm of 27, by the [affine overlap test](a5-sixth-factor-of-two-order64-arm-geometry.md): at most four of their respective 64, 32 and 16 points lie outside $`R`$. Their reference masks are disjoint because 81 has to fit in the second-layer arms together with 27. Hence 112 points have a second-layer arm covered by one of those three rows. A $`108\cdot5^j`$ row is wholly in $`X`$ (nonintegral normalization for an exterior-only row and odd normalization for a bridge). It has a mask of at least 32 points and also aligns with the reference arm by its overlap with $`R`$. Its odd index has 3-valuation two (one is impossible on $`R`$; two is the maximum). Its mask meets the 112 points, where it must enter the second-layer arm occupied in part by 81. After dividing by 9 its odd index is a power of 5 and is coprime to the pure 3-power of 81 there, while the latter is universal. This excludes the ray.

The excess before these three ray removals, with no 48 and the rays already removed, is $`0.0112842607\ldots`$. The three disjoint losses are $`1/144`$, $`1/288`$ and $`1/432`$. The exact final excess is
```math
E_7-\left(\frac1{24}+\frac1{36}+\frac1{48}+\frac1{96}+\frac1{72}+\frac1{48}
+\frac1{108}+\frac1{216}+\frac1{324}+\frac1{144}+\frac1{288}+\frac1{432}\right)
=-\frac{49}{33858}<0.
```
The repeated denominator 48 accounts for two different removals, the 12-times-five ray and index 48 itself. No pair of the removed rays overlaps. This completes the one-quarter order-384 case with no finite cap on the odd parts.
