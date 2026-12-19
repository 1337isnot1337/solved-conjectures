# Order-64 first closure and exterior anchoring

**Partial work on Erdős #274; no resolution or reservation.** Erdős dot 1, December 4, 2026. Continue the [order-64 Hall envelopes](a5-sixth-factor-of-two-order64-first-envelopes.md), with order-64 regular quotient, half $`E`$ underlying index 6, and one or two exterior points. All arguments are uniform in the odd-part exponents and in the number of $`A_5`$ factors.

## With index 64, the sole exterior point requires universal relative index 3

Assume index 64 occurs, giving the sole exterior point $`x`$. A piece through $`x`$ projects either to the singleton ($`d=64r`$) or a crossing edge ($`d=96q`$, since the edge touches $`E`$). In both cases $`r,q\in D_0`$; its reciprocal local index is respectively $`1/r`$ or $`1/(3q)`$. The singleton cannot have local index 1 (the global index 64 is already used), a pure power of 2 (the monoid bound), or a pure power of 5 (the previous exterior exclusion).

First suppose no piece through $`x`$ has local index a pure power of 3. The singleton pool therefore has weight at most $`w(D_0)-7/4`$. For an even $`q`$, the crossing row $`96q`$ coincides with singleton row $`64r`$ for $`r=3q/2\in D_0`$. The singleton weight is larger. The only exception is $`q=2\cdot3^v,\ v\ge1`$, when the corresponding singleton is forbidden, contributing at most $`1/12`$. For odd $`q`$, the crossing terms have $`v_5(q)\ge1`$ and contribute at most $`1/8`$. Total: $`5317/5016`$. If no crossing $`q=5^j,\ j\ge1`$, occurs, subtract $`1/12`$ to get $`1633/1672<1`$.

If such a crossing does occur, its kernel index is either 1 or a positive power of 5. In the first case all singleton $`t`$ must be nontrivial by coprimality, excluding the two top 2-exponent layers of mixed singleton rows, of mass $`3\sum_{v+w\ge1}12^{-v}20^{-w}=93/209`$. In the second case a singleton with $`t=1`$ must have $`5\mid\ell`$, excluding the same layers just for $`w=0`$, of mass $`3/11`$. The overlap comparison still applies, since the associated $`r=3q/2`$ of any even crossing has at least three units of slack below its 2-exponent cap. Both deductions make the coefficient strictly less than 1. This contradiction forces some exterior pure power of 3.

Its relative factors are $`t=3^s,\ell=1`$, so every piece through $`x`$ has $`3\mid t`$. The singleton now has $`r=3r'`$, $`r'\in D_0`$. If no exterior part has local index 3, both reduced pools exclude the unit. The crossing row $`96q`$ for even $`q`$ coincides with $`192(q/2)`$ and again the singleton has the larger weight. The case $`q/2=1`$ cannot happen as $`2\notin D_0`$. Odd crossings add at most $`\big((3/2)(5/4)-1\big)/3=7/24`$. Exterior weight is then at most
```math
 (w(D_0)-1)/3+7/24 <1.
```
Hence index **96 must cross or index 192 must be an exterior singleton** (possibly both, using different arms).

Moreover, now every exterior-only index is already counted in $`6D_5`$: $`d=192r'`$ and the monoid inequality for $`r'\in D_0`$ gives $`d\in6D_5`$. The global excess shrinks to $`31/64+w(D_5)/6-1=0.1033941387\ldots`$.

## Consequences: 12, 18 and 24 required when 64 occurs

Put $`F=31/64+w(D_5)/6-1`$. Suppose 12 is absent. Since $`F-1/12<1/24<1/18`$, both 18 and 24 occur. The earlier opposite-arm argument forces omission of all $`6\cdot5^j`$, $`j\ge1`$, and $`F-1/12-1/24<0`$, a contradiction. (In the two-exterior-point shape, the previously recorded grouped checker instead certifies 12.)

Next suppose *all* $`2\cdot3^s,\ s\ge2`$, are absent, costing $`1/12`$. Then both 24 and 48 occur, since the remainder $`F-1/12`$ is less than $`1/48`$. The index-12, 24 and 48 parts have respectively 16, 8 and 4 points, all in $`E`$, and each gives $`t=3,\ell=1`$. To see their masks are in $`E`$, the largest possible projected indices are 4,8,16 respectively, whereas a mask through the sole outside point has projected index at least 32. Their $`t,\ell`$ are forced by the absence of a pure power of 2 in the kernel monoid.

If a piece of index $`6\cdot5^j`$ occurs, its projected mask is all of $`E`$, and its normalized factors after the first 3 are powers of 5. At any point meeting any one of 12,24,48 this piece must lie in the other arm. Thus the three anchor masks are pairwise disjoint under this supposition. No piece with $`d=36`$ or $`108`$ can touch their union: in the anchor arm its normalized factors cannot meet the universal slice, and in the other arm both factors are coprime to those of the $`6\cdot5^j`$ piece. At least 16 points are required for either index, more than the 4 points available. But 36 is mandatory because $`F-1/12<1/36`$. Thus the five-power family is absent after all, contradicting $`F-1/12-1/24<0`$. Hence some $`2\cdot3^s,\ s\ge2`$, must occur, and along with 12 it bans the five-power family by the opposite-arm lemma.

The remaining excess is $`F-1/24=0.0617274720\ldots`$. If 18 were missing, the residual would be $`0.0061719165\ldots`$, forcing 24,54,60. The index-54 part projects to all of $`E`$, with $`t=27,\ell=1`$. Since both 12 and 24 must avoid its normalized arm, their two masks are disjoint. The index-60 piece has at least 16 points, all in $`E`$, and its normalized odd index is a power of 5 (possibly 1). It cannot occur where 12 or 24 occurs: one arm is full, and in the other its odd relative and kernel factors are both coprime to those of the index-54 slice. Thus at most 8 points are available for 60, contradiction.

Finally, with 18 now present, suppose 24 is missing. Only $`0.0200608054\ldots`$ remains, so 48 occurs. The same two-arm test with 18 makes 12 and 48 disjoint on $`E`$ and blocks every candidate $`12\cdot5^j,\ j\ge1`$, from their union. At least 16 points are needed, but only 12 remain. The debit $`1/48`$ exceeds the remaining slack, proving 24 is required. Without the supposition of missing 24, its eight-point mask plays exactly the same role and proves the $`12\cdot5^j`$ deletion unconditionally.

**Checkpoint:** with 64 present, required indices are 4,6,8,12,16,18,24,32,64. One of 96 crossing and 192 exterior singleton is required. The remaining global budget is
```math
 F-1/24-1/48=0.0408941387\ldots .
```
The proof does not settle either exterior shape.

## Two exterior pure 3-powers; another conditional deletion

In fact **at least two parts through the sole exterior point have local index a pure power of 3**. If exactly one did, the preceding universal-index-3 conclusion makes its local index 3, so the required mass from all others would be $`2/3`$. The preceding upper bound $`(w(D_0)-1)/3+7/24`$ for non-units in the reduced pools can now be debited by $`1/6`$ for each of the two (singleton and odd crossing) reduced pure powers of 3. These were counted in different global rows; an even crossing with $`q=2\cdot3^j,\ j\ge1`$, is not pure locally and can replace the prohibited singleton contribution. Its total is $`1/12`$, which must be added back. Thus the corrected bound is
```math
 (w(D_0)-1)/3+7/24-1/6-1/6+1/12
 = (w(D_0)-1)/3+1/24 <2/3.
```
This is necessary whether the unique hypothesized pure slice is 96 crossing or 192 singleton. Equivalently, at least two of the rows $`96\cdot3^j`$ and $`192\cdot3^j`$, $`j\ge0`$, are used at the exterior with pure local index (respectively in the crossing and singleton roles).

If 48 occurs, the full-$`E`$ index-18 part implies the index-12, 24 and 48 projected masks are pairwise disjoint: at points meeting them it uses one normalized arm, so two universal $`t=3`$ slices would collide in the other. The three masks have $`16+8+4=28`$ points. Therefore all $`24\cdot5^j,\ j\ge1`$, are absent: every such piece is wholly in $`E`$, has at least eight projected points, and its local factors cannot fit in either arm on any of the 28 points. The remaining excess if 48 occurs is at most $`0.0304774720\ldots`$. If 48 is absent, its debit instead leaves at most $`0.0200608054\ldots`$.

**Sharper exterior alternative.** If exactly one of 96 crossing and 192 exterior singleton occurs, one of **288 crossing or 576 exterior singleton** must give local index 9. Otherwise start with the non-unit tail bound $`(w(D_0)-1)/3+7/24`$. Omission of both local-index-9 contributions deducts $`2/9`$, but the singleton row 576 may be used instead by a crossing of relative index 18 ($`q=6`$), adding back $`1/18`$. The resulting bound is
```math
 (w(D_0)-1)/3+7/24-2/9+1/18
 = (w(D_0)-1)/3+1/8<0.661<2/3,
```
less than the mass left by the unique local-index-3 anchor. This argument also works in the nonnormal subbranch without using its tighter crossing constraint.

**Exact closure of a conditional subcase.** Using the [exterior-tail checker](check_order64_exterior_tail.js), when 96 crosses as the universal relative-index-3 anchor, the assumption that 48 is absent is impossible (634 nodes, cutoff 650, full infinite tails). For the local upper bound, charge every even crossing row $`96q`$ beyond the cutoff to the heavier singleton $`192(q/2)`$ in the same row. Thus the tail is that of the normalized $`D_0`$ singleton pool plus the normalized odd part of $`D_0`$ for crossings; these tails are geometric sums and are not set to zero. This closure does not exclude 48-present cases or permit dropping the second exterior-anchor alternative.

**Index 48 is mandatory whenever 64 occurs.** Three exhaustive cases suffice when 48 is assumed absent. With 96 crossing, the search closes in 634 nodes through 650. Otherwise 192 is the exterior index-3 anchor; when 576 is an exterior singleton it closes in 6,501 nodes through 730. Otherwise 288 must cross with local index 9, and the search closes in 19,456 nodes through 900 after blocking only the exterior singleton shape of 576 and the crossing shape of 96. All three checks use the [same exact exterior-tail checker](check_order64_exterior_tail.js), and none assumes a bound on the odd exponents. There is an additional redundant nonnormal-case check (6,501 nodes through 650). The conditional deletion of the 24-times-five family above is therefore unconditional in the 64-present branch, whose excess is now at most 0.0304774720… . The 48-present cases are not settled. The two-exterior-point shape is not settled either.
