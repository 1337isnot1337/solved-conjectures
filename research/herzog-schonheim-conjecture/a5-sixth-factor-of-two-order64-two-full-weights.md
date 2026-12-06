# Exactly one of 576 and 1152 reaches full exterior weight

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the remaining regular order-64 mixed exterior, [the two indices cannot both take lower-weight roles](a5-sixth-factor-of-two-order64-two-lower-crossings.md). Here the joint full-weight hypothesis also leads to a contradiction.

Use the closed and open points defined in the lower-weight analysis, with 480 a full exterior pair and 768 a singleton. At each exterior point, two additional rigid D10 slices (other than 192 and 384) cannot meet in odd support. A new $`t=1`$, 5-free part is impossible at closed and must project to C5 at open. Both facts follow from the small A5 census evaluated on the fixed D10/S3, 384 and 768 cylinders and on 288 wherever it is present.

Suppose both rows have full exterior weight. Then 576 is the exterior-only pair $`(t,\ell)=(3,6)`$, and together with 288 it fills two distinct $`K`$-cosets in odd projection at both points. Index 1152 cannot be a pair with $`(1,36)`$, since its D10 projection would meet 288 at a restricted point. Thus 1152 is a pair $`(3,12)`$ or a singleton $`(3,6)`$.

There is a point $`z`$ where no further D10 projection can occur at **any** odd element:
- If 1152 is a singleton, take its point. The three rigid D10 odd supports of 288,576,1152 are disjoint there, fill all three $`K`$-cosets, and prohibit any further D10 coordinate projection.
- If 1152 is a C5 pair, take the closed point. There a C5 slice cannot meet an extra D10 slice (either there is already an extra D10 from 384, or 384 and 768 supply two permanent C5 cylinders). In particular 1152 must take the third $`K`$-coset there, since its index is 3 and it avoids 288 and 576. A new D10 projection cannot enter this third arm or either of the D10-supported arms.

Now no paired additional $`\ell=6`$ slice can occur. In the exceptional even-crossing ray $`d=96\cdot3^j,\ j\ge2`$, the only admissible exterior role is a four-point crossing with $`t=3^j,\ell=6`$ (the pair or edge local index would be a pure 3-power). Its full loss is
```math
 \sum_{j\ge2}\frac1{6\cdot3^j}=1/36.
```
In the exterior-only ray $`d=192\cdot3^j,\ j\ge2`$, the full-weight pair would again have $`t=3^j,\ell=6`$, with local index $`2\cdot3^{j+1}`$; a singleton would be pure 3 and a crossing contributes at most half. Deduct at least
```math
 \sum_{j\ge2}\frac1{4\cdot3^{j+1}}=1/72.
```
Here the $`j=1`$ anchors 288 and 576 are not charged. The two families are disjoint in the envelope (their global 2-exponents are 5 and 6). The remaining excess is at most $`387/418+1/8-1-1/36-1/72=0.0091706539\ldots`$.

It follows that an additional $`t=1`$ five-free slice actually occurs at the open point, projecting to C5. If not, both points would forbid the additional $`t=1`$ five-free type and the [upper exponent two-ray omission](a5-sixth-factor-of-two-order64-force-768.md) would lose $`1/88>0.0091706539\ldots`$. Those rays have global 2-exponents at least 9 and are disjoint from the preceding debits. Now **at both** points every rigid $`(3,12)`$ C5 slice must avoid every extra rigid D10 slice in odd projection: at open their meeting gives three C5 and an extra D10 (two are whole-odd-fiber C5s), and at closed the same obstruction or two extra D10 plus C5 applies. A further projected D10 also cannot enter the odd support of any such C5 slice by the same census.

The row 2304 is required since its maximum weight $`1/72`$ exceeds the residual. It is exterior-only because the crossings are inadmissible; it cannot be a pair $`t=1,\ell=72`$ at the closed point. The singleton $`(1,36)`$ has D10 projection, forbidden at either point for $`t=1`$. So 2304 is a singleton $`(3,12)`$. Wherever it occurs, its odd support is the whole third $`K`$-coset, since it must avoid 288 and 576.

There is now **no** further D10 projection at either point.
- If 1152 is a D10 singleton, its own point $`z`$ is saturated as above. The C5 singleton 2304 cannot use that point and must take the third arm at the other, blocking new D10 there.
- If 1152 is a C5 pair, its odd support avoids the two full D10 arms of 288 and 576 at both points after the extra open-point C5 is accounted for. Thus 1152 blocks any new D10 projection in the third arm at both points, and 288,576 exclude it in the other arms.

Return to the ray $`d=192\cdot3^j,\ j\ge2`$. Only crossings were left in its earlier half-debit. An edge has local 2-exponent 1 and so forces $`\ell=6`$, no longer possible. A four-point crossing has local 2-exponent 2, so its kernel index is 12 or 36 by the monoid inequalities with no factor 5. Kernel 36 projects to D10, no longer possible. Kernel 12 gives a rigid C5 coset. This last possibility fails as follows.

- If 1152 is a D10 singleton, at its point all odd elements are in one of the three extra D10 supports of 288,576,1152. An additional C5 slice cannot meet any of these: at open it would give three C5 with an extra D10 (the extra whole-odd-fiber C5 is known); at closed the same is true if 384 is a pair, or it gives two extra D10 and one C5 if 384 is a singleton. A four-point crossing has to reach this point, and is impossible.
- If 1152 is a C5 pair, work at **whichever exterior point contains 2304**. At this point the two index-three C5 slices 1152 and 2304 must both avoid the full D10-supported $`K`$-cosets of 288 and 576, so they occupy the same third $`K`$-coset. A new C5 slice cannot meet the two D10 arms. In the third arm, if the point is open or is closed with 384 a pair, it would give five C5 cosets (two permanent, 1152,2304 and the new coset) alongside 480's V4. If the point is closed with 384 a singleton, it would give three C5 alongside the extra D10 of 384. Both packings are forbidden. Thus a four-point crossing is impossible at this point as well.

There is no remaining crossing role. Deducting the other half of the ray now loses a further $`1/72>0.0091706539\ldots`$, a contradiction. Therefore **576 and 1152 cannot both attain full exterior weight**. Combined with the exclusion of both lower weights, exactly one is full. Which one remains unresolved, and the full conjecture is not settled.
