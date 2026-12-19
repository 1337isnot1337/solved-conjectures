# One exterior pure-three point is impossible

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the regular order-64 Hall shape with no index 64, suppose exactly one exterior point $`x`$ meets a slice of local index a positive 3-power; call the other point $`y`$. This case is impossible, whether the first odd kernel is normal or not. Together with the [two-pure-point proof](a5-sixth-factor-of-two-order64-both-exterior-three-impossible.md), **neither** exterior point can have a pure-3 slice. The [nonnormal estimate](a5-sixth-factor-of-two-order64-kernel-synchronization.md) then excludes the nonnormal branch altogether. The proofs here are analytic, apart from the use of the preceding established Hall reduction.

## Exterior bound and initial anchors

Every piece through $`x`$ has $`3\mid t`$. The family $`64\cdot5^j,\ j\ge1`$, is absent: any such piece would be an exterior singleton at $`y`$, giving a pure 5-power there, and consequently every piece at $`y`$ would have local index divisible by 5. With $`W=W_5(D_0)`$, the singleton pool at $`y`$ then has weight at most $`W`$; the exterior-only pair pool $`d=96r`$ has local index $`3r`$, giving $`W/3`$. An edge crossing $`y`$, with row $`96q`$ and local index $`3q`$, is counted in the same pair pool at identical weight. Four-point crossings $`d=48q`$ with $`q`$ even are dominated by a pair in the same row $`96(q/2)`$; odd $`q`$ contribute at most $`1/8`$, because $`5\mid q`$. For a pair/singleton overlap $`d=192s`$ with $`5\mid s`$, $`s,2s\in D_0`$, the smaller pair weight $`1/(6s)`$ is duplicate. Deducting these copies gives
```math
 W+W/3+1/8-(W-12/209)/6<1 .
```
The deduction remains valid since potentially overlapping even crossings have no higher weight than the pair. This proves the omission.

All parts except the pure-2 anchors are in $`6D_5`$, with the possible exception of exterior singletons at $`y`$. For a singleton write $`d=64r`$, $`r=2^u3^v5^w\in D_0`$. If $`v=0`$, the row has $`u,w\ge1`$ (index 64 is absent and pure 5 was excluded); the weight at scale $`r`$ is $`1/4-1/19=15/76`$. If $`v\ge1`$, the row is outside $`6D_5`$ only for the two highest $`u`$-levels; their weight at scale $`r`$ is $`3(1/11)(20/19)=60/209`$. Therefore the global excess is at most
```math
 F=15/32+w(D_5)/6-1+(15/76+60/209)/64
 =0.0953386662\ldots .
```
As before, $`F_d`$ denotes omission of $`d\cdot5^j,\ j\ge1`$, costing $`1/(4d)`$.

Index 12 is forced by the [first envelope](a5-sixth-factor-of-two-order64-first-envelopes.md); here also $`F-1/12<1/24,1/18`$ forces 24 and 18 if 12 is missing, giving $`F_6`$ and contradiction. If no $`2\cdot3^s,\ s\ge2`$, occurs, the same debit $`1/12`$ forces 24,36,48. The [two-pure-point argument](a5-sixth-factor-of-two-order64-both-exterior-three-impossible.md) now applies verbatim on $`E`$: if a $`6\cdot5^j`$ piece occurs, the universal masks of 12,24,48 must be disjoint and the index 36 piece has fewer than 16 points available. Thus $`F_6`$ and contradiction. Having some $`2\cdot3^s,\ s\ge2`$, along with 12, proves $`F_6`$ by the opposite-arm test. The excess $`F-1/24<1/18`$ forces 18.

If 24 is absent, 48 is required since the excess is then $`0.01200533\ldots`$. With 12 and 48, the opposite arm to 18 has at least 18 points already filled, implying $`F_{12}`$ (its indices need at least 16 points). Its debit exceeds that excess. Thus 24 is present, and 12 and 24 give $`F_{12}`$ unconditionally. The excess is now $`0.0328386662\ldots`$.

## Closing the odd layers

If 48 is absent, the excess $`0.01200533\ldots`$ forces 36 and 54. Their second-layer interaction with 18 on the masks of 12 and 24 gives $`F_{18}`$, as shown in the [two-pure-point proof](a5-sixth-factor-of-two-order64-both-exterior-three-impossible.md). Since $`1/72>0.01200533\ldots`$, this is impossible. Thus 48 is present. Its mask is **wholly in $`E`$**: its only crossing option would meet both exterior points with local index 3, contradicting the hypothesis on $`y`$. Consequently the universal masks of 12,24,48 occupy 28 $`E`$-points on the side opposite 18. This gives $`F_{24}`$ by the eight-point footprint. Excess $`0.0224219996\ldots`$ forces 36.

If 54 is absent, the remaining excess $`0.0039034810\ldots`$ forces 162. The same proof for $`F_{18}`$ uses 162 in place of 54, since its local index over all of $`E`$ is a higher pure 3-power with trivial kernel, equally obstructing the five-power candidate within the second-layer arm. Again the debit $`1/72`$ is too large. Hence 54 occurs and $`F_{18}`$ holds unconditionally. Residual $`0.0085331107\ldots`$ forces 72. Now the affine-arm argument from the [sole-exterior closure](a5-sixth-factor-of-two-order64-sole-exterior-closure.md) gives $`F_{36}`$: 36 and at least half of the mask of 72 in the reference arm use disjoint masks (54 occurs throughout their reference arm), totaling at least 20 points, which forbid $`36\cdot5^j`$ there and leave fewer than its required 16 points. The residual $`0.0015886662\ldots`$ forces 108 and 162.

Now the third-layer argument for $`F_{54}`$ from the [sole-exterior proof](a5-sixth-factor-of-two-order64-sole-exterior-closure.md) applies unchanged. No relevant mask can touch the exterior here: 108 has projected index at most 4, and 162 and $`54\cdot5^j`$ have projected index 2. The whole-$`E`$ option of 108 with $`t=9,\ell=6`$ is obstructed against 54 at a reference point of 36 (the other second-layer arm is full there). Thus 108 has a 16-point mask with $`t=27,\ell=1`$ wholly in the reference arm. It meets the union of the reference masks of 36 and 72 (at least 20 points). At such a meeting, 54 and 108 fill two distinct third-layer arms, leaving 162 in the third and excluding $`54\cdot5^j`$ by normalized coprimality of its five-power factors with 162. The debit $`1/216>0.0015886662\ldots`$ is a contradiction. In particular no deletion of the possibly crossing $`48\cdot5^j`$ family is needed here.
