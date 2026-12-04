# The quotient range with 2-part at most 32 and 3-part at most 81

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. If a finite group $`G`$ has normal $`N\cong A_5^k`$ and $`|G/N|=2^e3^a5^b`$ with $`e\le5,\ a\le4`$, then every partition into at least two left subgroup cosets repeats an index. There is no bound on $`b`$ or $`k`$, and the extension is not assumed split. This is not a solution of the Herzog–Schönheim conjecture.

The [previous theorem](a5-fifth-factor-of-two-three-part-at-most-27.md) covers $`a\le3`$; the [2-part-16 theorem](a5-quotient-at-most-four-factors-of-two.md) covers $`e\le4`$. For a quotient-minimal counterexample, the [pure-two branch](a5-fifth-factor-of-two-pure-two-closed.md) has now been excluded, and the usual smoothness argument rules out a pure-five anchor. Thus only $`e=5,\ a=4`$ in the pure-three branch needs a check.

## Higher pure-three anchors, without an odd-part bound

The [preceding reductions](a5-fifth-factor-of-two-pure-three-force24-unbounded.md) force 3, 6, 9, 12, 18 and 24 at arbitrary odd parts, and exclude the $`5^j`$ multiples of 3, 6, 12 and 24 for $`j\ge1`$. If 48 is present then the $`5^j`$ multiples of 48 are also absent. The [higher-anchor checker](check_pure_three_32_higher_anchors.js) uses the same local degree-four action test and keeps the whole permitted reciprocal tail in each case.

- If no pure $`3^s`$ with $`s\ge3`$ occurs, deduct $`1/18`$ for their whole reciprocal mass. Charge $`1/48`$ if 48 is absent, or $`1/192`$ for its forbidden family if 48 is present. Both searches close through 550 (136 and 170 nodes). Thus such a pure power occurs, projects to $`U`$, and with 18 the opposite-domain lemma excludes all $`9\cdot5^j`$.
- If 48 is then absent, the excess is $`0.0331771664\ldots<1/27`$, so 27 is mandatory in this test. The search through 900 closes in 5,368 nodes. Hence 48 is mandatory.
- When 48 is present and 27 is absent, the excess is $`0.0117651294\ldots<1/81`$, so 81 is mandatory and projects to $`U`$. The search through 900 closes in 156 nodes, forcing 27 as well.

Hence all of 3, 6, 9, 12, 18, 24, 27, 48 are mandatory without an odd-part cap. The excluded $`5^j`$ families have bases 3, 6, 9, 12, 24 and 48.

## The remaining finite 3-part check

At $`a=4`$, a candidate root index $`d/3=2^u3^j5^w`$ also satisfies $`j\le u+w+3`$ from the kernel-index lower bound, and the local projected odd index has $`v_3(t)\le3`$ after the $`S_3`$ action. The [earlier 3-tail lemma](a5-third-factor-of-two-small-three-part.md) deducts $`1/126`$ for the excluded exponent tail (disjoint from these family exclusions). After imposing the forced anchors and this tail bound, the [standalone checker](check_pure_three_32_3part81.js) through 900 closes in **46,310 nodes**. The entire allowed tail beyond 900 is still credited, and all primal comparisons use integers. This handles $`e=5,a=4`$ and completes the stated class.

The same relaxation does not yet close at $`a=5`$ through 900; a surviving relaxed arrangement is not a counterexample. No reservation or PR.
