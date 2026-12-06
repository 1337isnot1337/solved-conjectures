# Exterior index 768 is mandatory

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the last regular order-64 mixed exterior, **768 must reach the exterior as a singleton of factors $`(t,\ell)=(1,12)`$**. This does not require the exterior quotient of order six to be cyclic. It strengthens the [previous conditional shape analysis](a5-sixth-factor-of-two-order64-no768-shapes.md) by deleting two infinite families at once.

Assume 768 does not reach the exterior. The excess is at most $`387/418+1/8-1-1/24=0.0091706539\ldots`$. In particular the shapes of 288, 576, 864 and 1728 in the cited shape analysis hold, and the index 1152 shape depends on whether 384 is a pair or singleton.

We first prove that **no additional exterior slice with $`t=1`$ and a 5-free kernel index can occur at either point**, excepting the already counted anchors 192 and 384. A new such slice projects to a proper coset on the distinguished $`A_5`$ coordinate (it must avoid the index-192 D10 cylinder); that projection index divides its 5-free kernel index. The only proper 5-free subgroup indices in $`A_5`$ are 6 and 12, corresponding to D10 and C5. Since $`t=1`$, it must project to its allowed D10 or C5 coset over every odd element. A fixed low rigid slice present at a given odd element must avoid the entire such projected coset, even if the new slice has a larger kernel index in the other coordinates.

*384 a pair.* At either exterior point, 384 supplies a whole-odd-fiber C5 cylinder. A proposed D10 coset would meet the odd support of the extra D10 slice of 288, requiring two extra D10 cosets and one C5 besides the index-192 D10 and index-320 S3 anchors. This is forbidden by the [exact small census](check_order64_a5_coordinate.js). For a proposed C5 coset, 1152 is a pair with $`t=3,\ell=12`$ by the shape analysis. Its odd support meets at least one of the extra D10 supports of 288,576,864 (an index-3 coset cannot avoid the first two whole $`K`$-cosets and the portion of the third supplied by 864). There would then be three C5 cosets (384,1152,new) and an extra D10, also forbidden.

*384 a singleton.* At its point the whole-odd-fiber extra D10 of 384 and the extra D10 of 288 occur together. They forbid either one more D10 or a C5. At the other point, 1152 is a singleton of factors $`(3,6)`$. There the three additional D10 slices from 288,576,1152 have odd index 3. If any pair of their odd supports intersects, there are two extra D10 cosets at some odd element, giving the same obstruction. If they are pairwise disjoint, the three supports cover all odd elements; the nonempty additional D10 slice from 864 then meets one of them. Either way the proposed whole-odd-fiber D10 or C5 slice is impossible at that point too.

Now consider the exterior-only global rows $`32\cdot12^v`$ and $`64\cdot12^v`$ for $`v\ge2`$. Each is mixed and was included in the exterior-only $`32D_1`$ pool. In either the pair or singleton role, the local 2-exponent is at least $`2v-1`$ while the total local 3-exponent is $`v`$. Therefore $`3\mid t`$ would leave kernel 2-exponent greater than $`2(v-1)`$, contradicting the kernel monoid. Thus any exterior-only role would require $`t=1`$ and 5-free $`\ell`$, now excluded. In a crossing role the local 2-exponent is even larger, while $`3\mid t`$ is necessary, so no crossing can use these rows either. They are distinct from the anchors.

Deleting both families subtracts
```math
 \sum_{v\ge2}\frac1{12^v}+\sum_{v\ge2}\frac1{2\cdot12^v}
 =1/132+1/264=1/88>0.0091706539\ldots .
```
These are weights in the original exterior-only pool; no exceptional crossing row was counted at those same indices. The excess becomes negative, a contradiction. The only admissible exterior shape of 768 is the indicated singleton: its pair would need local index $`24`$, inadmissible, and the crossing parameters are pure-2 nonunits. The 768-present branch remains to be treated.
