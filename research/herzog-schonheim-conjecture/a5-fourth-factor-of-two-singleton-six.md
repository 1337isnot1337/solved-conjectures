# Four factors of 2: the singleton index-6 branch

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. Suppose $`N\cong A_5^k`$ is normal in a finite group $`G`$, and $`Q=G/N`$ has order $`16\cdot3^a5^b`$. Consider a minimal counterexample within the family of [four-factor reductions](a5-fourth-factor-of-two-first-actions.md) in the pure-3 branch. Use its quotient $`G/L=S_3`$ and $`T=L/N`$ (2-part 8). If the universal index-6 part projects to a singleton in $`S_3`$, then index 12 occurs and the families $`6\cdot5^j`$ and $`12\cdot5^j`$ are absent for all $`a,b`$ and $`j\ge1`$. The entire singleton branch is impossible when $`a\le3`$. When $`a=4`$ and indices 24 and either 27 or 81 occur, both 36 and 48 must occur.

Throughout, the universal index-9 part projects to an edge $`U`$, and indices not divisible by 9 cannot touch $`U`$. The index-6 part fills one point outside $`U`$; write $`x`$ for the other point outside $`U`$. An odd-index part other than 3 must project to an edge; if it touches $`x`$, the odd relative index of its slice is coprime to any universal pure 2-power slice at $`x`$. Relative indices in $`L`$ are $`d/3`$ on edges and $`d/6`$ on singletons. An edge through $`x`$ necessarily meets $`U`$ at its other endpoint. Its projected relative index in $`T`$ is multiple of 3 at both endpoints because it must avoid the $`T`$-projection of index 9 on $`U`$; projected indices are identical at the two endpoints.

## A uniform 5-mass test at the exceptional point

Suppose the only availability at $`x`$ after specified full slices is one remaining subcoset with index $`P=2^r`$ in $`L`$, obtained by successive normal index-2 cuts in $`T`$, with $`0\le r\le3`$. For $`r=0`$ the entire fiber is available. All other parts meeting $`x`$ are contained in that subcoset there, with normalized relative index obtained by dividing their relative $`L`$-index by $`P`$. Write $`D_t=\mathop{\mathrm{sat}}_3(M)\{2^i:0\le i\le t\}`$, where $`M`$ is the kernel index monoid. The normalized relative indices lie in $`D_{3-r}`$ for singletons and $`3D_{3-r}`$ for edges. The latter claim uses the preceding multiple-of-3 restriction on the projected relative index, which persists after division by $`P`$.

If any singleton has normalized relative index a nontrivial pure 5-power, then every other part meeting the remaining subcoset must have normalized relative index divisible by 5 by coprimality. For a fixed projection size the normalized indices are distinct, since they are the global indices divided by the same factor, so the mass available to cover the subcoset is at most
```math
\left(1+\frac13\right)W_5(D_{3-r}),\qquad
W_5(D_t)=\frac34+2^{-t}\left(\frac{579}{836}-\frac34\right)<\frac34.
```
Here $`W_5`$ sums reciprocals over multiples of 5. The initial value $`579/836`$ is the earlier [monoid sum](a5-fourth-factor-of-two-first-actions.md) for $`D_0`$; alternatively sum over exponents $`v\ge0,w\ge1,0\le u\le 2(v+w)`$. For $`D_t`$ extend the upper bound on $`u`$ by $`t`$, which gives the displayed value by summing the geometric series. The bound is strictly less than 1. Therefore no global $`6P\cdot5^j`$ part can occur: it has to miss $`U`$ and hence is a singleton at $`x`$, with normalized relative index $`5^j`$. This holds for every $`j\ge1`$.

## Force index 12 with no bound on the 3-part

With the whole fiber available at $`x`$, the test removes $`6\cdot5^j`$, costing $`1/24`$. The [base excess](a5-fourth-factor-of-two-first-actions.md) after the prior exclusion of $`3\cdot5^j`$ is
```math
E_4=\frac16-\frac1{16}\left(\frac54-\frac{725}{836}\right).
```
If 12 were absent, the remaining excess $`E_4-1/24-1/12<1/45`$ would force 18,24,27,45. Index 24 must be a singleton at $`x`$ with universal relative index 4: a lower projected 2-part would leave an impossible pure 2-power kernel index. Index 18 cannot project only to $`x`$, since its singleton relative index 3 there would meet index 24. The odd parts 27 and 45 must project to all of $`U`$, as their odd slice indices are incompatible with the universal index 4 at $`x`$. At a point of $`U`$ that index 18 meets, indices 9,27 supply in $`T`$ disjoint universal cosets of indices 3,9. Index 18 yields a universal $`T`$-coset of index 3 or 6 (its $`T`$-index must have a factor 3 and cannot leave a pure 2-power kernel index), and 45 yields a $`T`$-coset of index 3 or 15. The [local opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md) excludes coexistence of the latter two cosets. Thus index 12 occurs.

The index-12 part is a singleton at $`x`$ occupying a full half. The 5-mass test with $`P=2`$ now removes $`12\cdot5^j`$, for another $`1/48`$. If index 24 occurs it is likewise a singleton at $`x`$, occupying half of the remaining half (an index-2 subgroup of that half is normal). For $`P=4`$ the test deletes $`24\cdot5^j`$, costing $`1/96`$. With 24 and 48 both present, 48 occupies another half of what is left at $`x`$; with $`P=8`$ the test deletes $`48\cdot5^j`$, costing $`1/192`$. At each step the lower slice is full over its projection because its relative index is a pure 2-power.

## Exclude the singleton branch at 3-part 27

The earlier reduction already excludes $`a\le2`$. When $`a=3`$, the exponent cap on $`d/3`$ loses an additional $`1/42`$, by the [finite-tail calculation](a5-fourth-factor-of-two-first-actions.md), disjoint from all the omitted families here.

If 24 is missing, the excess $`E_4-1/24-1/48-1/42-1/24<1/45`$ forces 18,27,45. The occupied half at $`x`$ from 12 now gives the same obstruction as above: 18 cannot be a singleton at $`x`$, 27 and 45 must project to $`U`$, and the local opposite-domain lemma applies.

If 24 is present, the remaining excess is $`E_4-1/24-1/48-1/42-1/96<1/18`$, forcing 18. The exponent cap allows no pure $`3^s`$ beyond 27. We handle 27 present and absent separately.

When 27 is present, it supplies the second universal odd slice of the local domain lemma; the quarter already forces 18 to lie within $`U`$, since its relative 2-part is at most 2. By that lemma $`9\cdot5^j`$ is impossible, because such a part is odd and necessarily meets 18 in a fiber over $`U`$. After its removal, the excess is below both $`1/36`$ and $`1/48`$, forcing 36 and 48. The next paragraph gives the resulting contradiction.

With 24 present, 36 must touch $`U`$: it cannot be just a singleton at $`x`$, where its relative index would be 6, incompatible with the quarter requirement. The same assertion holds for 72 if 48 is present, since a singleton relative index 12 is incompatible with the eighth requirement. In a fiber over $`U`$, the slices of 36 and 72 are universal over $`T`$, with projected index 6 or 12, and 12 or 24, respectively, according as singleton or edge. This uses the factor 3 forced by the index-9 slice and the impossibility of a pure 2-power kernel index.

If the two universal odd slices from 9 and 27 occur, either 36 or (in the eighth case) 72 excludes the entire $`18\cdot5^j`$ family in the presence of 18. Indeed these parts cannot touch $`x`$. If 18 is a singleton in $`U`$, it fills the local domain at that point, so the candidate and 36 or 72 must be singletons at the other point; their projected local indices are $`3\cdot5^i`$ and $`3\cdot2^t`$, respectively. If 18 is an edge, the candidate must be an edge with $`T`$-index $`6\cdot5^i`$ at each point, by the two-coset lemma excluding odd projected indices. The earlier three-coset obstruction for $`6,6\cdot5^i,6`$ or 12 also holds for third index 24: in the available domain and then in the complement of the first coset the two later relative indices are $`5^i`$ and a power of 2, so they intersect by coprimality. This follows in both the normal-arm and the two-point descriptions exactly as in the linked proof. Losing $`18\cdot5^j`$ costs $`1/72`$, greater than the excess $`E_4-1/24-1/48-1/42-1/96-1/36-1/192`$ in the 27-present case (the subtraction of $`1/36`$ is for the omitted $`9\cdot5^j`$ family).

### If 27 is absent

After subtracting $`1/27`$ from the preceding budget, the excess is less than $`1/108`$, forcing 36,45,48,54,72,108. In particular the remaining slice at $`x`$ is an eighth. Index 45 occupies the whole edge $`U`$, with $`T`$-index 3 or 15 and $`N`$-index 5 or 1 at both endpoints. At each endpoint, its projected coset is disjoint from the universal coset of index 3 from the index-9 part. All the parts 18,36,54,72,108 have 5-free slice indices and hence their $`T`$ projections must avoid 45 as well (their $`N`$-indices are coprime to 5).

In a fiber of $`U`$, all these projections must lie within one domain of measure $`1/3`$ in $`T`$. If the index-3 subgroup is normal, the $`T`$-projection of 45 lies in one of the other two arms with relative index 1 or 5, and every 5-free projection avoiding both anchors has to lie in the third arm. If the index-3 subgroup is nonnormal, use its $`S_3`$ action; 45 projects to an edge with odd relative index 1 or 5. The 5-free projections cannot share an endpoint with that edge, by the same relative coprimality. They lie over the opposite edge, giving the same bound. Neither argument needs their 3-adic exponent to be exactly one.

Indices 18,36,72 have universal slices over $`T`$ wherever they meet $`U`$ by the earlier calculation. Index 54 stays entirely within $`U`$: neither of its possible slice indices at $`x`$ is divisible by 8. If singleton, its $`L`$-index 9 is universal. If edge, its $`L`$-index is 18; the only options for the $`T`$-index are 3 (with $`N`$-index 6) and 18 (universal). In the $`T`$-index-3 case it fills the domain in projection at both endpoints, contradicting disjointness from the universal index-18 part. So index 54 is universal on $`U`$ in all cases that survive. Index 108 also lies within $`U`$ since neither 18 nor 36 is divisible by 8.

Thus at each endpoint the five projected cosets (counting only those that meet it) are pairwise disjoint: the first four are universal, and only 108 need not be. Summing over both $`U`$ points, the total measure in copies of $`T`$ is at least
```math
\frac6{18}+\frac6{36}+\frac6{54}+\frac3{72}+\frac6{108}
=\frac{17}{24}>\frac23.
```
All the terms are lower bounds from actual slice density; for the index-72 part, the weaker term allows one endpoint in $`U`$ and the other at $`x`$. This exceeds the domain budget, finishing the branch at $`a=3`$.

## A further restriction at 3-part 81

Suppose $`a=4`$ and 24 occurs. After excluding $`6\cdot5^j,12\cdot5^j,24\cdot5^j`$ and subtracting the $`1/126`$ finite tail, the excess is $`0.06189005\ldots`$. To force 27 or 81, losing both would cost only $`4/81`$, so this argument by itself does not force either. The following restriction is conditional on at least one of them occurring.

Under that condition there is a second universal odd slice at both endpoints, so the same proof excluding $`9\cdot5^j`$ applies, provided 18 occurs. If 18 is absent, the leftover excess $`0.06189005\ldots-1/18<1/48`$ forces 36 and 48. The slices of 36 meeting $`U`$ are of index 6 or 12, and the second odd anchor and 9 again exclude $`9\cdot5^j`$ at that endpoint. This costs $`1/36`$, more than the leftover excess. Hence 18 occurs and $`9\cdot5^j`$ is absent.

After these family exclusions, the excess is between 0.03411 and 0.03412. If 48 is absent this falls below $`1/72`$, forcing 36, which excludes $`18\cdot5^j`$ in the quarter configuration as proved above, contradicting the budget. If 48 occurs, the $`48\cdot5^j`$ exclusion lowers the excess below 0.02891. Should 36 be absent, losing $`1/36`$ forces 72, again excluding $`18\cdot5^j`$ and giving a contradiction. Therefore both 36 and 48 occur when a second pure odd anchor is present.

**Remaining gap:** The edge index-6 branch at 3-part 27, the singleton branch at larger 3-parts, the pure-2 branch without a normal odd Hall subgroup, and the unrestricted conjecture are not settled here. No reservation or PR.
