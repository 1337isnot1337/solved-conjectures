# The first odd arms in the aligned order-192 A4 case

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. In the [aligned A4 Hall quotient](a5-sixth-factor-of-two-order192-a4-alignment.md) of order 192, indices **12,18,24 are forced**, and the index-six and index-twelve times-five families are absent. This holds with or without index 64, uniformly in the odd exponents. The branch is not yet ruled out.

## No pure local 5-power in a free half

Use the two free halves of the [boundary reduction](a5-sixth-factor-of-two-order192-a4-boundary-collisions.md), each of normalized global size $`1/6`$. In one such half, wholly contained parts of global index $`d`$ have distinct local indices $`d/6\in D_5`$. Cross-layer rows use a third of their global mass in each free half; their total global mass is at most $`1/32`$ because they all spend a third in the sparse layer's two-point remainder. Thus their mass normalized in a free half is at most $`2/32=1/16`$. Each $`Z`$-edge spends equally much in the residual $`Z`$ of its layer and in the free half; this is at most $`2/192`$ global mass in the free half, or $`1/16`$ normalized. Hence the two sorts of boundary pieces together contribute at most $`1/8`$.

If any piece had local pure index $`5^s,\ s\ge1`$, coprimality would force all local indices there to be divisible by 5. The normalized mass of the contained rows would then be at most $`3/4`$ (the full reciprocal sum of smooth $`2,3,5`$ numbers divisible by 5), too small even with the boundary contribution. This proves no local pure 5-power. In particular the $`6\cdot5^j`$ rows are absent: as shown in the alignment argument, their $`B`$-index must be 6, filling the projected free half with one local odd 5-power.

The [global envelopes](a5-sixth-factor-of-two-order192-a4-alignment.md) after this debit are
```math
 F^{A_4}_--1/24=0.0653907496\ldots,\qquad
 F^{A_4}_+-1/24=0.0732032496\ldots .
```
These are below $`1/12`$, forcing 12 and some $`2\cdot3^s,\ s\ge2`$. Index 12 has projected index 12 and is universal on 16 points wholly inside a free half: it cannot cross an $`A_4`$-fiber boundary into $`Z`$ because that would require at least eight $`Z`$-points. Its local index in that half is 2. Denote this half by $`E_A`$, and the other by $`E_B`$. The pure higher row $`2\cdot3^s`$ has projected index 6 and gives a local odd pure 3-power, hence must be in $`E_B`$.

## The next two anchors

Any $`12\cdot5^j`$ piece, $`j\ge1`$, must stay in $`E_A`$: its projected index is 6 or 12 and it cannot reach $`Z`$; its local index in the half has no factor 3, disallowing $`E_B`$. Index 6 projection covers the whole half and meets the universal index 12, so only projected index 12 is possible. Its projected mask is exactly the 16-point complementary half to 12, with pure relative local index $`5^j`$.

If 24 or 48 occurs, it touches $`E_A`$ and rules out this pure 5-power in the complementary half. Their only $`B`$-projection is their full global index (the unused 2-power in the kernel would otherwise be inadmissible); 24 is wholly in a free half, and 48 may be a $`Z`$-edge but cannot stay wholly in $`Z`$. Each gives a pure local 2-power wherever it meets a free half, even for the $`Z`$-edge role of 48, and so must meet $`E_A`$. Any such meeting point lies in the complement of the universal 12 mask. This proves $`F_{12}`$ whenever at least one of 24 and 48 occurs. Here $`F_d`$ denotes the absence of all $`d\cdot5^j,\ j\ge1`$.

The following local observation will also be used. If 18 and 54 occur, both lie in $`E_B`$ (respectively $`t=3,9`$ on the full projected half, with $`\ell=1`$). Then 36 has projected index 12 with $`t=3,\ell=1`$: its index-6 projection would have $`t=1,\ell=6`$ (the other case leaves a pure-2 kernel), impossible over all of $`E_A`$ because of 12 and over all of $`E_B`$ because of 18. If 36 is in $`E_B`$, it implies $`F_{18}`$: at one of its projected points, the universal odd index-3 slices of 18 and 36 occupy two arms, while 54 occupies part of the third. A $`18\cdot5^j`$ piece would project to the whole $`E_B`$ (its local odd index excludes $`E_A`$). Its two factors after division of the relative odd index by 3 are five-powers, coprime to the normalized 54 factors $`(3,1)`$ in that third arm.

If neither 24 nor 48 occurs, debit $`1/24+1/48`$. The resulting excess, $`0.00289075\ldots`$ without 64 or $`0.01070325\ldots`$ with 64, forces 18,36,54. The preceding $`F_{18}`$ implication would exceed this excess if 36 were in $`E_B`$. Thus 36 lies in $`E_A`$, fills the complementary projected half to 12 with a pure relative index-3 slice, and rules out $`12\cdot5^j`$ over that full complement. Its debit $`1/48`$ again exceeds the excess. Therefore at least one of 24 and 48 is present, and $`F_{12}`$ holds unconditionally.

Now if 24 is absent, 48 is present, and after $`F_{12}`$ the excess with 24 absent is precisely the same pair of small numbers just computed. Again 18,36,54 are forced, and $`F_{18}`$ would contradict the bound if 36 were in $`E_B`$. So 36 is in $`E_A`$, projecting to the entire complement of 12. But 48 is universal over its $`B`$-mask and has to touch that complement, impossible in a fiber occupied by 36. This proves 24 is required. Finally, omitting 18 after $`F_6,F_{12}`$ alone is too costly: $`F^{A_4}_--1/24-1/48`$ and $`F^{A_4}_+-1/24-1/48`$ are both less than $`1/18`$.

The next available consequences are that 36, if present, must lie in $`E_B`$ (24 would meet its full complementary mask in $`E_A`$), and if 54 is also present then $`F_{18}`$ follows. If 48 occurs, it rules out $`24\cdot5^j`$: those rows have projected index at most 24, are wholly in $`E_A`$, and would have to occupy all eight points outside the universal 12 and 24 masks, meeting 48 there. The two layer shapes have not yet been fully closed.
