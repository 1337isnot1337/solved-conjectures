# Indices 24 and 18 are mandatory in the pure-three branch for unbounded odd parts

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. Once the [unbounded index-12 result](a5-fifth-factor-of-two-pure-three-force12-unbounded.md) is combined with the index-4 local action test, the pure-three branch at quotient 2-part 32 also forces 24 and 18 for all odd parts. There is no bound on $`a,b,k`$. This does not exclude that branch.

## Force 24

The [first-action reduction](a5-fifth-factor-of-two-first-actions.md) gives mandatory $`3,6,9,12`$ and rules out $`3\cdot5^j,6\cdot5^j,12\cdot5^j`$, for $`j\ge1`$. Assume 24 is absent. The excess
```math
E_5-\frac1{24}-\frac1{48}-\frac1{24}=0.0505382774\ldots<1/18
```
forces 18 and at least one pure $`3^s`$ with $`s\ge3`$ (their entire reciprocal weight is $`1/18`$). The [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md) applies exactly as in the first-action reduction: 18 touches the $`S_3`$ edge $`U`$ occupied by the index-9 projection, and the pure $`3^s`$ part and any $`9\cdot5^j`$ lie over $`U`$. Thus $`9\cdot5^j`$ is absent for $`j\ge1`$. Deduct $`1/36`$, leaving $`0.0227604996\ldots<1/27`$. Index 27 is now mandatory on $`U`$.

The [checker](check_pure_three_32_force24.js) runs the same projected $`S_3`$ and local degree-four relaxation as the missing-12 proof, with this budget and a cutoff of 550. It retains the entire permitted tail and uses no odd-exponent cap. The branch closes in **1,083 nodes**. Thus 24 is mandatory.

## Force 18

By the [same quarter/eighth geometry](a5-fifth-factor-of-two-first-actions.md), 24 excludes $`24\cdot5^j`$ for $`j\ge1`$; if 48 occurs, it also excludes $`48\cdot5^j`$. These geometric deductions are independent of the odd-part caps in the earlier result. Assume 18 absent. If 48 is absent, charge $`1/48`$; if it is present, charge $`1/192`$ for its excluded family instead. The resulting worst excess is the latter:
```math
E_5-\frac1{24}-\frac1{48}-\frac1{96}-\frac1{192}-\frac1{18}
=0.0210243886\ldots<1/36 .
```
Both 27 and 36 are therefore mandatory. Already after 24, the part of the complement outside $`U`$ is one quarter in one fiber or two eighths in different fibers. Index 36 must meet $`U`$: a singleton entirely outside has relative index 6, whose projected 2-part cannot enter a quarter or eighth. An edge entirely outside has relative index 12, whose projected 2-part cannot enter either eighth when two exterior fibers are available. In a common fiber with $`U`$, the index-36 relative $`T`$-projection has index 6 or 12: it must be divisible by 3 to miss the universal index-3 relative slice of 9, and no nontrivial pure 2-power is available in the kernel-index monoid. Hence it is universal over the $`A_5^k`$ kernel in that fiber.

With the universal relative indices 3 and 9 from 9 and 27, the opposite-domain lemma now excludes every $`9\cdot5^j`$, whose projected relative index at that fiber is $`3\cdot5^i`$. The additional reciprocal loss $`1/36`$ exceeds the remaining excess. This contradiction forces 18. The presence of 48 and a second pure 3-power at unrestricted $`a`$ are still unproved. No reservation or PR.
