# The quotient range with 2-part at most 32 and 3-part at most 243

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. If finite $`G`$ has $`N\cong A_5^k`$ normal and $`|G/N|=2^e3^a5^b`$ with $`e\le5,\ a\le5`$, then every partition into at least two left subgroup cosets repeats an index. There is no bound on $`b,k`$ and no splitting assumption. This is not the full conjecture.

The [previous theorem](a5-fifth-factor-of-two-three-part-at-most-81.md) covers $`a\le4`$; the [2-part-16 proof](a5-quotient-at-most-four-factors-of-two.md) covers $`e\le4`$, and the [pure-two branch](a5-fifth-factor-of-two-pure-two-closed.md) is excluded without an odd-part cap. A quotient-order-minimal counterexample in the indicated class therefore has $`e=a=5`$ and lies in the pure-three branch.

Use the [mandatory anchors and excluded families](a5-fifth-factor-of-two-pure-three-force36.md), including 36 and the excluded $`18\cdot5^j`$ family. At $`a=5`$, additionally $`j\le u+w+4`$ for $`d/3=2^u3^j5^w`$ and $`v_3(t)\le4`$ for each projected index $`t`$ within the $`S_3`$ kernel. Deduct the [3-exponent tail](a5-third-factor-of-two-small-three-part.md) of $`1/378`$; it is disjoint from the explicitly excluded families.

In the [exact checker](check_pure_three_32_3part243.js), both cases use the normalized exterior and the two relative degree-three action types at the endpoints of the index-9 edge $`U`$. The local tests include the universal index-4 action reduction of the [omitted-12 proof](a5-fifth-factor-of-two-pure-three-force12-unbounded.md). If 96 is absent, deduct $`1/96`$ and test both exterior shapes left by 48. If 96 is present, [the exterior becomes one sixteenth](a5-fifth-factor-of-two-pure-three-present96.md) and the $`96\cdot5^j`$ family is forbidden, costing $`1/384`$. In that case a row projecting onto the whole edge $`U`$ has equal projected index in the next degree-three action at both endpoints; the checker enforces this equality of indices but does not require exact matching of the subgroup labels, yielding a relaxation.

| 96 | Exterior | Normal relative index 3 | Nonnormal relative index 3 |
|---|---|---:|---:|
| Absent | One eighth | 865 | 39,257 |
| Absent | Two sixteenths | 383 | 12,625 |
| Present | One sixteenth | 3,967 | 130,858 |

All six counts are exhausted nodes, not search caps. The omitted-96 runs keep the entire permitted tail above 1,100; the present-96 runs keep the entire permitted tail above 1,800. Hence $`a=5`$ is closed. The higher pure-three range is unresolved. No reservation or PR.
