# A normal A5 power with smooth quotient of 2-part at most 64

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. Let $`G`$ be finite with $`N\cong A_5^k`$ normal and $`|G/N|=2^e3^a5^b`$, where $`e\le6`$. Every partition of $`G`$ into at least two left subgroup cosets repeats a subgroup index. This has no restrictions on $`a,b,k`$, or on the extension class. The full Herzog–Schönheim conjecture remains open.

Fix $`k`$ and take a least-quotient-order counterexample in the stated class. The [previous theorem](a5-quotient-at-most-five-factors-of-two.md) covers $`e\le5`$. At $`e=6`$ a pure prime-power global index is necessary: the reciprocal sum of all mixed positive $`2,3,5`$-smooth indices is exactly one, and a finite distinct set cannot attain that total. The simple-power index restrictions make each pure prime-power part universal over $`G/N`$. Pure five is impossible by coprime index and the reciprocal bound $`3/4`$ for all 5-divisible smooth indices. The [first-action deductions](a5-sixth-factor-of-two-first-anchors.md) supply the pure-two and pure-three anchors.

## Pure two

The [odd Hall reduction](a5-sixth-factor-of-two-pure-two-odd-hall.md) yields regular order 64 for the degree-four $`V_4`$ and $`D_8`$ images, or order 192 for $`A_4`$ and $`S_4`$ images.

- The [regular order-64 closure](a5-sixth-factor-of-two-order64-regular-closure.md) treats both presence and absence of global 64.
- The order-192 $`A_4`$ closure is in commits [95476a1](https://github.com/1337isnot1337/solved-conjectures/commit/95476a1d1098beb6d32de60d1b5ae367cae8cf21) and [a07ed62](https://github.com/1337isnot1337/solved-conjectures/commit/a07ed62ab1d2330badc1c1839219da576f41b42c).
- The order-192 $`S_4`$ case closes [without global 64](a5-sixth-factor-of-two-order192-s4-no64-closure.md) and [with it](a5-sixth-factor-of-two-order192-s4-with64-closure.md).

## Pure three

The [initial](a5-sixth-factor-of-two-first-anchors.md) and [second anchors](a5-sixth-factor-of-two-pure-three-second-anchors.md) give the exterior cuts. The [odd-radical reduction](a5-sixth-factor-of-two-pure-three-odd-radical-reduction.md) yields quotient order 192, 576, or 2880. Orders [2880](a5-sixth-factor-of-two-pure-three-order2880-closure.md) and [576](a5-sixth-factor-of-two-pure-three-order576-closure.md) are excluded, and order 192 closes [without 96](a5-sixth-factor-of-two-pure-three-order192-without96-closure.md). In the last order-192 case, [with 96](a5-sixth-factor-of-two-pure-three-order192-final-closure.md), odd-arm alignment leaves a unique exterior point and positive excess $`731/1625184`$. The index-288 times-five ray is impossible, removing $`1/1152`$ and making the total possible reciprocal mass less than one.

All finite packing certificates used in these reductions apply necessary masks and intersection conditions only and retain the full permissible infinite reciprocal tail beyond their cutoffs. The final contradictions are therefore not bounded-odd-part numerical cases.
