# Index 16 at quotient 2-part 128 in the pure-two branch

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. At 2-part 128 in the quotient-minimal smooth-quotient normal $`A_5^k`$ setting, the pure-two branch forces 16 in all four degree-four images. This is an anchor reduction, not a closure at 128.

The [uncapped result](a5-uncapped-pure-two-first-anchors.md) forces 4, 6 and 8. Use the [2-part-64 Hall analysis](a5-sixth-factor-of-two-pure-two-odd-hall.md) with the new 2-part. As there, all four images have the envelope $`\{4\}\cup6D_6\cup8D_4`$ with intersection $`24D_4`$ between the last two pools. The envelope excess is $`1/4+w(D_6)/6+w(D_4)/12-1=0.1785287081\ldots`$. The [exact omission checker](check_pure_two_128_force16.js) enumerates only necessary local masks and credits the entire tail.

For $`S_4,A_4`$, omitting 16 is impossible by the exact tests, which close in 72,638 and 3,611 nodes through 700.

For $`D_8,V_4`$, the [uniform exterior lemma](a5-regular-pure-two-uniform-exterior.md) excludes $`8\cdot5^j`$. With 16 absent the residual $`0.0847787081\ldots`$ is slightly above $`1/12`$, so one cannot force 12 or a larger $`2\cdot3^s`$ by the earlier strict inequality. Split explicitly:

1. If 12 is absent, debit $`1/12`$.
2. If 12 occurs but all $`2\cdot3^s`$ for $`s\ge2`$ are absent, debit their full mass $`1/12`$ and remove their finite rows from the checker.
3. Otherwise 12 and some $`2\cdot3^s`$, $`s\ge2`$, occur. Because 8 is already present, the half geometry places that higher relative 3-power and every $`6\cdot5^j`$ on the half $`E`$ from 6; any other eligible half would meet the universal 8 slice at coprime relative index. Index 12 must touch $`E`$, since exterior-only indices are in $`8D_4`$. As in the smaller stage, the opposite-domain lemma excludes the $`6\cdot5^j`$ family. This loses $`1/24`$.

For $`D_8`$ the three exact tests close in 13, 53 and 4324 nodes through 850; for $`V_4`$ they close in 19, 67 and 1531. Thus 16 occurs. The regular/dihedral images now also exclude $`16\cdot5^j`$ by the same exterior lemma. No claim on 32 or closure of the branch.

## Remove the cap for two images

Replace each $`D_j`$ by $`D_\infty`$ and the envelope excess by $`3/16`$. The same three-way $`V_4`$ split applies: neither earlier forcing inequality is assumed, and the uniform exterior lemma supplies absence of the 8 ray even without an exponent cap. The [uncapped exact checks](check_pure_two_uncapped_v4_a4_force16.js) close its three branches through 1000 in 19, 67 and 8143 nodes. The $`A_4`$ test closes in 10099 nodes with no further conditions. Thus 16 is mandatory in both $`V_4`$ and $`A_4`$ without any prime-exponent cap. For the uncapped $`D_8`$ test the relaxed search still finds a feasible low-index profile in branch 3, and the uncapped $`S_4`$ test hits 160000 nodes; neither is a mathematical counterexample or certificate.

## Index 32 for the Klein-four image at 128

After 16, exclude both the 8 and 16 five rays by the uniform exterior lemma. At 2-part 128 the same finite-index driver contradicts omission of 32 with those two debits and the known 6, 8 and 16, in 24358 nodes through 750. This forces 32 in the Klein-four image and consequently excludes its own five ray. The corresponding dihedral check reached its node cap; 64 is not settled by this computation.
