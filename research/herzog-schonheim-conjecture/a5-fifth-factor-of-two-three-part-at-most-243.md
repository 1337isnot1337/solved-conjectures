# The quotient range with 2-part at most 32 and 3-part at most 243

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. If $`G`$ is finite with normal $`N\cong A_5^k`$ and $`|G/N|=2^e3^a5^b`$, $`e\le5,\ a\le5`$, every partition into at least two left subgroup cosets repeats an index. This holds for arbitrary $`b,k`$, with no splitting assumption. It does not settle the full conjecture.

The [previous class theorem](a5-fifth-factor-of-two-three-part-at-most-81.md) handles $`a\le4`$, the [2-part-16 theorem](a5-quotient-at-most-four-factors-of-two.md) handles $`e\le4`$, and the [pure-two branch](a5-fifth-factor-of-two-pure-two-closed.md) is excluded without an odd-part cap. The only case left for a quotient-minimal counterexample in this class is $`e=a=5`$ with a pure-three anchor.

Use the [forced indices through 36 and 48](a5-fifth-factor-of-two-pure-three-force36.md), including the absent $`18\cdot5^j`$ family for $`j\ge1`$. The $`3`$-part-243 bound gives $`j\le u+w+4`$ for $`d/3=2^u3^j5^w`$, and $`v_3(t)\le4`$ for each projected local index in the $`S_3`$ kernel. The [3-exponent tail bound](a5-third-factor-of-two-small-three-part.md) deducts $`1/378`$, disjoint from the charged families.

If index 96 is absent, deduct $`1/96`$ and use the two exterior shapes following 48. If it is present, the [exterior reduces to one sixteenth](a5-fifth-factor-of-two-pure-three-present96.md) and the full $`96\cdot5^j`$ family is absent, costing $`1/384`$. For that case also require equal sizes for the masks in the next degree-three action at both endpoints of $`U`$ when a part projects over the whole edge $`U`$; this follows from identifying the two slices as left cosets of one subgroup. Matching the actual subgroups is not needed for this relaxation.

The [standalone checker](check_pure_three_32_3part243.js) uses the exact local degree-four reduction and exhausts:

| Index 96 | Exterior | Normal relative index 3 | Nonnormal relative index 3 |
|---|---|---:|---:|
| Absent | One eighth | 865 | 39,257 |
| Absent | Two sixteenths | 383 | 12,625 |
| Present | One sixteenth | 3,967 | 130,858 |

The omitted-96 runs account for the entire permitted tail beyond 1,100, and the present-96 runs for the entire permitted tail beyond 1,800. These cutoffs do not restrict the partition in the theorem. All six branches close, proving the indicated class. Higher pure-three parts remain unresolved; no reservation or PR.
