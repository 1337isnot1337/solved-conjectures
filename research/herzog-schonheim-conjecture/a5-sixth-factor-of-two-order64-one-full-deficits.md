# An exterior three-arm seal sharpens the one-full-weight alternatives

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the last regular order-64 exterior, exactly one of 576 and 1152 has full exterior weight. The following bounds sharpen the two alternatives; they do not eliminate them.

Use $`S=387/418+1/8-1=0.0508373\ldots`$, and the closed/open points from the [lower-weight analysis](a5-sixth-factor-of-two-order64-two-lower-crossings.md). Call a point *sealed* if its three full $`K`$-arms are occupied by extra rigid D10 or C5 slices and these prohibit any further D10 projection there. In particular, when an additional $`t=1`$, 5-free part is present at open, **both** exterior points have the following property: an extra rigid index-three D10 slice and a rigid index-three C5 slice cannot meet in odd projection, nor can two extra D10 slices meet. The open-point C5 pair of whole-odd-fiber projections (the existing C5 anchor and the new one) gives the first obstruction, and the established closed-point census gives the other. Thus three $`K`$-arms occupied by those rigid slices seal the point. The same property holds at the closed point alone regardless of open.

Sealing either point would exclude every additional paired or crossing-both D10-supported part. In particular it would remove the full exceptional crossing ray $`96\cdot3^j,\ j\ge2`$, costing $`1/36`$; and it would remove the full pair roles of $`192\cdot3^j,\ j\ge2`$, costing at least $`1/72`$ after allowing their possible crossings. The reasons are the local 2-exponents and forced $`\ell=6`$ factorizations from the [two-full-weight proof](a5-sixth-factor-of-two-order64-two-full-weights.md). Thus when the deficit budget is smaller than $`1/24`$, **neither point may be sealed**.

In all cases the row 2304, if it reaches the exterior, must be a singleton with $`(t,\ell)=(3,12)`$: crossings are inadmissible; the $`t=1,\ell=72`$ pair hits the closed point; the $`t=1,\ell=36`$ singleton has D10 projection, forbidden at both. If there is no additional $`t=1`$ five-free part at open, subtract $`1/88`$ for the two saturated rays $`32\cdot12^j,64\cdot12^j,\ j\ge2`$, as in the [proof forcing 768](a5-sixth-factor-of-two-order64-force-768.md).

## 576 takes lower weight, 1152 takes full weight

The first loss $`1/36`$ leaves $`0.02305954\ldots<1/24`$. Suppose an additional $`t=1`$ five-free piece at open occurs. At each point 288 gives a full D10 $`K`$-arm.
- If both 576 and 1152 are D10 singletons, they must use different points (else three disjoint D10 arms would seal one). Then if 2304 occurs, its C5 arm at its point would fill the third arm, sealing that point.
- If one of 576,1152 is a D10 singleton and the other is a C5 part reaching both points, the point of the D10 singleton would be sealed. This is impossible.
- If both are C5 parts reaching both points, they must agree in their $`K`$-arm at each point: both avoid the 288 arm and different arms would seal a point. Any 2304 C5 singleton must share that same arm where it occurs. At open and at closed with 384 a pair this would give five C5 cosets alongside 480's V4; at the singleton-384 closed point it would give three C5 alongside an extra D10. Both counts are forbidden by the exact census. Thus 2304 is absent from the exterior here too.

So either there is no new $`t=1`$ five-free slice, costing $`1/88`$, or 2304 loses its full exterior row, costing $`1/72`$. The residual excess is at most
```math
 S-1/36-1/88=0.01169590\ldots .
```
In particular 864 must cross both points and 1728 must reach the exterior, because either row's omission would cost $`1/54`$. If 2304 is absent, the tighter excess $`0.00917065\ldots<1/108`$ forces 1728 to take its full exterior pair.

## 576 has full weight, 1152 does not

If 1152 is absent at exterior, the debit $`1/36`$ gives the same initial excess $`0.02305954\ldots`$. If 2304 occurs and there is an additional $`t=1`$ five-free part at open, its C5 arm would seal its point alongside the two full D10 arms of 288 and 576. Thus again either 2304 is absent or no additional $`t=1`$ five-free part exists, and the same residual $`0.01169590\ldots`$ applies.

If 1152 is present at lower weight it is an edge of type $`(3,12)`$, costing $`1/72`$. It cannot reach the closed point, since there it would already supply the third arm alongside 288 and 576 and seal it, costing $`1/24> S-1/72`$. It must use the open point, where it similarly forbids the presence of an additional $`t=1`$ five-free part. The residual is therefore at most $`S-1/72-1/88=0.02558479\ldots`$.
