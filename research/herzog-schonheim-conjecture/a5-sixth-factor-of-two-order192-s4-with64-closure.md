# The order-192 S4 case with 64 is excluded

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. This closes the index-64-present order-192 $`S_4`$ case. Together with [the no-64 closure](a5-sixth-factor-of-two-order192-s4-no64-closure.md) and the preceding regular and $`A_4`$ reductions, it completes the pure-two branch at quotient 2-part 64 for the normal $`A_5^k`$ kernel and $`2,3,5`$-smooth quotient. The pure-three branch at 2-part 64 and the full conjecture are not settled here.

## The remaining projected positions

After the [index-96 ray and the two-way debit](a5-sixth-factor-of-two-order192-s4-with64-exclude-ray96.md), the global reciprocal excess is at most $`1877/1444608`$, whether or not the index-64 ray has a member. It is smaller than both $`1/640`$ and $`1/720`$. Those two indices are in the surviving pool in both alternatives, so **640 and 720 are mandatory**. The index 640 is pure-2 projected at 64 with $`(t,\ell)=(1,10)`$: a relative odd factor 5 would leave forbidden pure relative kernel index 2. By [parity alignment](a5-sixth-factor-of-two-order192-s4-pure-alignment-and-ray48-plus64.md), its mask is exactly $`Z`$, the three spare points in the special cells of the live parity, one per fiber. All universally projected rows are disjoint from $`Z`$ because of 640.

The universal index-96 mask must therefore lie wholly in the final pair $`R`$. It avoids the full 6 and 18 masks, and the only available points outside $`R`$ after those masks and the pure anchors are in $`Z`$. The [forced 192](a5-sixth-factor-of-two-order192-s4-with64-force144-162-192.md) has either projected index 192 universally or projected index 64 with $`(t,\ell)=(3,1)`$. The latter would meet 640 at the unique available point of the sparse-6 fiber in the live parity; their relative factors are coprime. Hence 192 is universal and also lies wholly in $`R`$ outside $`Z`$.

After the pure anchors, 12,24,48,96,192, the final pair $`R`$ has exactly two free projected points. In fact before 12,24,48,96,192 there are 33 points there, and these universally projected masks, which all lie entirely in $`R`$, remove $`16+8+4+2+1=31`$. One free point is the special point of the live parity, in $`Z`$, and the other lies above a nonspecial original cell.

It follows that **every projected index-48 mask except the universal 48 is wholly inside the full 18 mask**. A size-four mask that reaches $`R`$ must be an edge with exactly two points in a single final fiber. It has to use both free points there, so it is in the live parity, on two distinct original cells. The original $`S_4`$ index must then be 6: original index 12 has just one original cell per visited fiber when it is an edge, and original index 24 is confined to one fiber. Its other endpoint cannot be in the 6 pair (too few spare points), and cannot be another final fiber. Thus it would reach the 18 fiber of the other parity. Its original index-6 mask is different from the 18 mask; in a common fiber their two-point sections are distinct, and avoiding the index-4 cell requires the new section to use the special cell. But the other parity has zero available points there. This rules out reaching $`R`$.

The size-four mask must therefore stay in the 18 pair (the sparse 6 pair could not accommodate two points per visited fiber). If its original index is 6, it is the unique original index-6 edge for the 18 pair and stays in the full 18 mask. If its original index is 12 or 24, each visited original cell requires at least two points, so the mask again cannot use the special cells and stays inside the full 18 mask.

## No coverage for 720

In fact no row of index $`144\cdot5^j`$ can occur, for $`j\ge1`$. Its projected index must be 48 with $`t=3\cdot5^r`$ and $`\ell=5^{j-r}`$, by the [relative-nine constraints](a5-sixth-factor-of-two-order192-s4-with64-nine-at-projected24.md) for projected indices 6,12,24 and the lower bound 64 for a pure-2 projection. Its size-four mask is inside 18. In every projected fiber it uses the arm opposite to 54; in that arm both relative factors are 5-powers. The union of the selected arms has mass $`1/144`$ and only 5-divisible visitors can meet it. No projected index-6 or index-12 parts meet the selected region: they use the 54 arm unless they are one of the universal or relative-three anchors, whose own contributions are incompatible with the proposed row.

The $`144D_2`$ pool contributes at most $`W_5(D_2)/144`$. For mixed projected indices, any other possible visitor has 2-valuation three, projected index 24, and 3-valuation at least three by the relative-nine condition. Its incidence is at most $`4/8`$, giving at most $`1/3456`$. Indeed all mixed projected visitors have $`3\mid t`$ on the 18 mask, so higher 2-valuations are in $`144D_2`$ (the $`18D_5`$ cap). For pure-2 projections, 3-valuation one contributes at most $`1/1152`$ using lower bound 64 and parity incidence one third. All higher 3-valuations not counted in the main pool have $`u>2+2(a+b)`$ where $`a\ge2`$ and $`b\ge1`$ are the 3- and 5-valuations; the full geometric tail contributes at most $`1/10032`$.

Consequently at most
```math
 W_5(D_2)/144+1/3456+1/1152+1/10032
 =1/144-1/1728
```
can cover the selected region, a contradiction. In particular the compulsory index 720 is absent. This finishes the with-64 case.
