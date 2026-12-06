# Index 8 is mandatory in the pure-two quotient-128 branch

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. At quotient 2-part 128, the pure-two branch forces 8 in all four original degree-four actions.

In $`V_4,D_8`$, use the [previous raw-pool argument](a5-sixth-factor-of-two-pure-two-odd-hall.md). If 8 is absent, either 16 is absent (debit $`1/16`$) or the 4-times-five ray is absent incompatibly with the universal exterior 16 (same debit). The remaining excess is
```math
 w(D_6)/2-1/2-1/8-1-1/8-1/16=0.0535287\ldots<1/18.
```
Thus 12 and 18 occur. If 16 is absent, the higher pure powers 32,64,128 have total reciprocal mass $`7/128`$ greater than this excess, so one occurs in the exterior. As at 64, the higher pure power prevents an odd-index slice on another half outside the index-6 half $`E`$, forcing 18 and the index-6 ray to project to $`E`$ and 12 to meet it. The opposite-domain argument on 6,18,12 excludes the 6-times-five ray under the index-8 omission hypothesis. These two exact omission cases close after 145 and 5 nodes for $`D_8`$, and 115 and 10 for $`V_4`$ (cutoff 850).

In $`A_4,S_4`$, the initial excess $`0.2410287\ldots`$ is smaller than the sum of the reciprocals of 8,16,32,64,128, so at least one of these pure higher indices occurs. The same projected point-stabilizer geometry as at 64 makes any other index-four-projected row avoid or have even relative index against it. Hence the pool is $`\{4\}\cup 6D_6\cup 8D_4`$, with intersection of the two infinite parts $`24D_4`$. The [exact omission checker](check_pure_two_128_force8.js) uses the resulting excess $`1/4+w(D_6)/6+w(D_4)/12-1`$ and closes in 468 nodes for $`S_4`$ and 148 for $`A_4`$ (cutoff 750). All four counts retain the entire permitted reciprocal tail. Further anchors and the full conjecture remain open.
