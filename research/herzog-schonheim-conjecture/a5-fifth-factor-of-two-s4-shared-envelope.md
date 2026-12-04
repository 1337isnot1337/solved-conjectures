# The actual order-96 quotients have a common S4 envelope

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. Both remaining pure-two $`S_4`$ branches satisfy the tighter index envelope $`\{4,8,16\}\cup6D_4\cup32D_0`$, for arbitrary odd parts of the original quotient. This is a restriction on possible counterexamples, not a solution of the conjecture.

Let $`L`$ be the order-96 quotient of the [odd-Hall reduction](a5-fifth-factor-of-two-order96-reduction.md), with quotient map $`\pi:L\to S_4`$. The intermediate kernel between $`L`$ and $`N=A_5^k`$ is of odd order modulo $`N`$. Therefore all parts of global index a pure power of 2 are universal over $`L`$, since the odd Hall subgroup and the $`N`$-index monoid contribute no factorization of a pure power of 2 except index 1. The mandatory 6 is already universal in $`S_4`$; its $`L`$-index is 6. The mandatory 18 projects to index 6 in $`S_4`$ and therefore in $`L`$, since 18 does not divide 96, with relative quotient index 3 and $`N`$-index 1. In particular its projected coset is disjoint from all universal projections.

We first use all universal anchors of indices 4, 6, 8, 16 and 32, mandatory by the [S4 anchor computation](a5-fifth-factor-of-two-order96-s4-anchors.md). The index-4 anchor is a translate of the preimage of a point stabilizer; translate the partition to assume it is that subgroup. The index-8 anchor projects to index 4 or 8 in $`S_4`$. Require a further index-6 mask for 18 disjoint from all five anchors.

The [GAP generator](classify_order96_s4.g) enumerates the normal subgroups of order four in all 231 groups of order 96 in the [Small Groups Library](https://gap-packages.github.io/smallgrp/doc/chap1.html), retaining precisely the kernels with quotient isomorphic to $`S_4`$. There are 17 group IDs, giving 19 quotient maps up to the choice of isomorphism with $`S_4`$; any such choice suffices because point stabilizers are conjugate. The [standalone checker](check_order96_s4_geometry.js) reconstructs each multiplication table from the right actions of the listed generators, enumerates all subgroups by adjoining an element and closing, and checks all five universal masks before asking whether 18 has room. Reproduce with:
```
gap -q -b classify_order96_s4.g | node check_order96_s4_geometry.js
```

- IDs $`(96,64)`$ and $`(96,227)`$ never fit the anchors in either branch.
- IDs $`(96,65)`$ and $`(96,67)`$ only fit when the index-8 part projects to index 8 in $`S_4`$.
- In **every** surviving placement of the five masks, no further coset of $`L`$-index $`2,4,8,16`$ avoids them. This includes the branch where the index-8 part has $`S_4`$-index 4, not covered by the earlier local argument.

All part projections to $`S_4`$ have even index, by the order-96 reduction, so their $`L`$-indices are even as well. The possible residual $`L`$-indices are thus $`6,12,24,32,48,96`$. The remaining relative factors are in $`D_0`$: the odd quotient index multiplies the $`N`$-index, without adding a factor of 2. The four residual multiples of 6 and 96 lie in $`6D_4`$, while 32 gives $`32D_0`$. The overlap $`6D_4\cap32D_0=96D_0`$, so the reciprocal excess is $`1/4+1/8+1/16+w(D_4)/6+w(D_0)/48-1=0.1047398325\ldots`$. In particular both infinite families $`8\cdot5^j`$ and $`16\cdot5^j`$ for $`j\ge1`$ are absent in both $`S_4`$ branches. The shared budget is still positive. The next step is to pack more rows with globally consistent $`L`$-cosets and odd residual indices. No reservation or PR.
