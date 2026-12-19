# The aligned order-192 A4 case with index 64 is excluded

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. The order-192 pure-two $`A_4`$ branch **with index 64** is closed, uniformly in the odd exponents and the number of $`A_5`$ factors. Neither location of index 288 has to be decided. The $`A_4`$ case without 64, $`S_4`$, and pure-three cases are not treated here.

Start from the [preceding exact excess](a5-sixth-factor-of-two-order192-a4-index64-force162.md), $`1253/361152`$, after $`F_6,F_{12},F_{24},F_{48},F_{18},F_{36},F_{72},F_{96},F_{54},F_{144}`$. The $`E_A`$ remainder has at most three projected points after 96, and $`Z`$ has at most one point per layer. The $`E_B`$ half $`32`$ points has global rows 18,54,162 projecting throughout, and the disjoint masks of 36,72,144 form a union $`W`$ of size 28. At every point of $`W`$, the first two odd arms are filled by 18 and one of 36/72/144. In the remaining arm, 54 fills a next-level arm and 162 occupies a nonempty slice in another. The 108 part has projected index 12, $`t=9,\ell=1`$, over a mask $`A`$ of size 16.

## First debit: the 108-times-five family

Index 216 is required since $`1/216>1253/361152`$. It must be in $`E_B`$, and its projected index is 24 with $`t=9,\ell=1`$. The larger-mask options (projected index 6 or 12) would hit $`W`$; there $`t`$ would have to be divisible by 9 to avoid the universal next-level slice of 54 in the third first-level arm. At these projected indices the remaining pure 2-power in the kernel makes this impossible. Write $`B_8`$ for its mask of size eight. On $`W`$, $`A`$ and $`B_8`$ are disjoint: in the unfilled first-level arm both are universal next-level index-three slices, and with 54 they would fill all three next-level arms, leaving no place for the full-half row 162. Let
```math
 Y_0=W\cap(A\cup B_8).
```
It has at least $`(16-4)+(8-4)=16`$ points.

A $`108\cdot5^j`$ piece needs at least 16 points entirely in $`E_B`$ (it cannot reach $`E_A`$ or $`Z`$). At a point in $`Y_0`$, the two first-level arms and two next-level subarms are already full, and 162 occupies a slice of the last option. The candidate must have $`9\mid t`$, and its factors normalized by 9 are coprime to 162's normalized $`(3,1)`$: its normalized odd part is a power of 5 and its kernel index has no factor 3 (the index carries only three factors of 3 in total, one in its projection). Thus its mask must avoid $`Y_0`$.

If $`|Y_0|>16`$ this is impossible by size. If $`|Y_0|=16`$, both $`A`$ and $`B_8`$ contain all four points outside $`W`$. A competing 16-point mask avoiding $`Y_0`$ must contain all those same four points and must intersect $`A`$ in exactly four points. But two half-cosets in an order-32 group have intersection 0, 8 or 16, never 4. A larger mask is plainly impossible. This proves $`F_{108}`$.

## Second debit: the 162-times-five family

After $`F_{108}`$ the excess is exactly $`1251/1083456=0.001154638\ldots`$, forcing 324,432 and 486 (no one was previously removed). The 432 row is in $`E_B`$ with projected index 48, $`t=9,\ell=1`$, on a mask $`C_4`$ of four points. $`E_A`$ has fewer than four points left, a $`Z`$-edge would require two $`Z`$-points, and the pure-2 projection option is impossible by its 2-part. For any smaller projected index it would meet $`W`$ without an admissible $`9\mid t`$. The full-half 486 has $`t=81,\ell=1`$ in $`E_B`$.

Put $`Y=W\cap(A\cup B_8\cup C_4)`$. All three next-level masks are pairwise disjoint on $`W`$ by the same saturation with 54 and 162. If $`|Y|=16`$, then $`Y=Y_0`$, and the four-point complement to $`W`$ is still wholly in $`A`$ and $`B_8`$.

Index 324 cannot be in $`E_A`$ or cross $`Z`$ given its projected size. It cannot have the projected index-6 option $`(t,\ell)=(9,6)`$ in $`E_B`$: in a fiber above $`Y_0`$, in the last available next-level arm its normalized factors $`(1,6)`$ are coprime to 162's $`(3,1)`$. Hence it has projected index 12 with $`t=27,\ell=1`$. Its 16-point mask necessarily meets $`Y`$: if $`|Y|>16`$, by size; if $`|Y|=16`$, if it avoided $`Y`$ it would intersect $`A`$ in precisely the four points outside $`W`$, the same impossible intersection of half-cosets.

Fix a meeting point of 324 with $`Y`$. After the first two odd arms (18 and a local first-level anchor) and the first two next-level arms (54 and a local next-level anchor) are removed, 162 and 324 fill two distinct subarms inside the last next-level arm. Index 486 takes the remaining subarm, with normalized relative odd index 3 after division by 27. A $`162\cdot5^j`$ piece would have projected index 6 and lie throughout $`E_B`$, since its induced odd index in the free half cannot coexist with index 12 in $`E_A`$. At the chosen meeting point it must take the very same remaining subarm as 486, with both factors after division by 27 powers of 5. Coprimality excludes it. This proves $`F_{162}`$, giving final excess
```math
 \frac{1253}{361152}-\frac1{432}-\frac1{648}
 =-\frac{421}{1083456}<0 .
```
This proves the asserted subcase, not the full conjecture.
