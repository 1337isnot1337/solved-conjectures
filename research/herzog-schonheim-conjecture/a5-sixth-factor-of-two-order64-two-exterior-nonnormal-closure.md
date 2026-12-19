# Closure of the two-point nonnormal order-64 branch

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. Suppose index 64 is absent in the regular order-64 Hall case; the exterior $`X`$ consists of two points. If the first odd kernel $`K`$ is not normal in $`Q`$, the case is impossible. This proof has no finite cutoff. The two-point normal branch remains.

The [nonnormal synchronization bound](a5-sixth-factor-of-two-order64-kernel-synchronization.md) forces a pure local 3-power at some exterior point $`x`$, and the [two-point arm argument](a5-sixth-factor-of-two-order64-both-exterior-three-impossible.md) precludes one at both points. Write $`y`$ for the other point. All pieces through $`x`$ have $`3\mid t`$. In particular, every exterior-only pair has local index $`3r,\ r\in D_0`$; since it also meets $`y`$, $`r`$ cannot be a pure power of 3 or 1. Every crossing has $`9\mid t`$ by synchronization: the four-point mask crossing both exterior points has $`d=144q`$, and the edge crossing one has $`d=288q`$, for $`q\in D_0`$. Their local indices are $`9q`$. Exterior-only singletons have $`d=64s,\ s\in D_0`$, with local index $`s`$ and $`s\ne1`$.

## The $`64\cdot 5^j`$ family is absent

If one of those indices occurs, it cannot touch $`E`$ or $`x`$ (no factor 3), so it yields a pure local 5-power at $`y`$. Every piece at $`y`$ would then have local index divisible by 5. Put $`W=W_5(D_0)=579/836`$. At $`y`$, the singletons have mass at most $`W`$, pairs at most $`W/3`$, and four-point crossings at most $`W/9`$. An edge crossing $`y`$ at $`d=288q`$ is already dominated by the exterior-only pair $`d=96(3q)`$ of identical local index, using the same global row. Here $`5\mid q`$, so this pair is included. For singleton and pair overlaps of the form $`d=192s`$ with $`s,2s\in D_0`$, $`5\mid s`$, the singleton supplies $`1/(3s)`$ and the pair $`1/(6s)`$; their combined bound may deduct the latter since the global row is used at most once. The condition $`2s\in D_0`$ omits exactly the highest 2-exponent for a given pair of 3- and 5-exponents, of mass $`(12/11)(1/19)=12/209`$. Thus coverage at $`y`$ would be at most
```math
 W+W/3+W/9-(W-12/209)/6<1.
```
This proves the asserted omission.

## The two exterior points cannot be covered

Average their two local masses. Put $`w=w(D_0)=2175/836`$. Exterior-only pairs contribute at most $`(w-3/2)/3`$, since $`r=1,3,9,\ldots`$ are unavailable. Singletons contribute at most $`(w-1-1/4)/2`$, since $`s=1,5,25,\ldots`$ are unavailable. For coincident pair and singleton rows $`d=192s`$ with $`s,2s\in D_0`$, both give averaged mass $`1/(6s)`$. Deduct one copy. Both options really are in the two bounding pools: $`2s\in D_0`$ ensures $`s\ne1`$, the pair parameter $`2s`$ is not a pure 3-power, and the singleton parameter $`3s`$ is not a pure 5-power. The deducted mass is $`(w-240/209)/6`$, dropping exactly the highest 2-exponent for each pair of 3- and 5-exponents.

The averaged mass of a four-point crossing at $`144q`$ is $`1/(9q)`$. If $`q`$ is even, the same row in the pair pool has parameter $`r=3q/2\in D_0`$, giving twice the mass. The exceptions $`q=2\cdot3^j,\ j\ge1`$, have forbidden pure-3 pair parameter and add at most $`1/36`$; $`q=2\notin D_0`$. If $`q`$ is odd it must have a factor 5, for otherwise the crossing itself would give both exterior points a pure 3-power. These odd contributions add at most $`1/24`$. The averaged mass of an edge crossing $`288q`$ is $`1/(18q)`$, dominated by the pair $`d=96(3q)`$ unless $`q`$ is a power of 3. For $`q=3^j,\ j\ge1`$, these edge rows are already counted at identical weight among the exceptional four-point crossings (whose parameter is $`2q`$). Only $`q=1`$ adds a new contribution $`1/18`$. Within a row that also matches a singleton, replacing the pair by a crossing does not enlarge the chosen maximum, so none of these comparisons invalidates the overlap debit.

The total bound is
```math
 (w-3/2)/3+(w-1-1/4)/2-(w-240/209)/6+1/36+1/24+1/18
 = 387/418 <1.
```
Thus the nonnormal branch cannot fill its two exterior points.
