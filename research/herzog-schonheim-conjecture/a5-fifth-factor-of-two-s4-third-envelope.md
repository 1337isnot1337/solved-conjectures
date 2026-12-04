# The mandatory thirds sharpen the order-96 S4 envelope

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. Both order-96 $`S_4`$ branches lose the families $`6\cdot5^j,12\cdot5^j`$ for $`j\ge1`$. If 48 occurs, they also lose $`24\cdot5^j`$. Some placements lose the entire extra $`32D_0`$ contribution except the required 32 itself. Neither branch is fully closed.

## The exact projection calculation

Use the [actual order-96 quotients and common envelope](a5-fifth-factor-of-two-s4-shared-envelope.md). After the universal anchors $`4,6,8,16,32`$, residual projection indices in $`L`$ are $`6,12,24,32,48,96`$. Indices 12 and 24 are therefore universal: every smaller available projected index dividing either would require a nontrivial pure 2-power factor in the residual group, which is impossible for the odd quotient and $`A_5^k`$. The same holds for 48 if it is present. Denote the index-6 projection of the part of global index 18 by $`X`$; its residual pair is $`(3,1)`$.

The [geometry checker](check_order96_s4_thirds.js) enumerates the universal masks (including 48 where applicable) and $`X`$ in each of 19 actual quotient maps. The universal masks and $`X`$ are pairwise disjoint as projected masks, since the universal parts fill their fibers. At each stage left and right translations by the index-4 anchor subgroup preserve all coset masks and their projected indices. Using the stabilizer of the earlier masks to pick a smallest next mask preserves a representative of every orbit.

In every surviving anchor placement, $`X`$ is the **unique** remaining index-6 mask. For each residual projected index $`h=6,12,24,32,48,96`$, record 0 if no mask avoids the universal anchors, 3 if there are masks but all meet $`X`$, and 1 if at least one also avoids $`X`$. The only signatures are:

| Index 48 | Possible signatures |
|---|---|
| Absent (possible only in the projected-index-4 branch) | 331111 |
| Present | 333111, 333011, 333311 |

A projected mask meeting $`X`$ must have relative odd quotient index divisible by 3, by two-level coprimality against $`(3,1)`$. Thus the 6 and 12 families above cannot occur: for a global denominator $`6\cdot5^j`$ or $`12\cdot5^j`$, the available projected divisors are among 6 and 12, and the required relative factor 3 is absent. The same argument adds the 24 family if 48 occurs.

## Exact leftover budgets

Relative to the previous excess $`0.1047398325\ldots`$, the first two families cost $`1/24+1/48=1/16`$. The third costs $`1/96`$ when 48 is present; if 48 is absent, charge its mass $`1/48`$ instead. This yields excesses $`0.0318231659\ldots`$ (present) and $`0.0214064992\ldots`$ (absent).

If the signature is 333011 or 333311, either no further index-32 projection exists or its relative odd quotient index has a factor 3. Then its contribution is contained in $`96D_0\subset6D_4`$. Lose the entire excess family $`(32D_0\setminus96D_0)\setminus\{32\}`$, of mass $`w(D_0)/48-1/32`$. The remaining excess is $`0.0088716108\ldots`$, forcing **54, 72, 90, 96 and 108** in these signatures.

One further pruning rule is available. If an uncovered point of $`L`$ can only be reached by singleton projections among the remaining masks, its fiber must be filled by the single universal part of global index 96. Indeed the fiber group's quotient over $`A_5^k`$ is odd, so the [at-most-four-factors-of-two theorem](a5-quotient-at-most-four-factors-of-two.md) forces a repeated relative index in any genuine partition of the fiber with at least two parts; all singleton projections scale by 96, making such a repeat impossible. Two such points rule out the placement. In the replay, 1,604 symmetry-filtered placements had two such points (hence are impossible); another 4,874 had exactly one, forcing the position of 96. These counts are of placements in the checker, not isomorphism classes. This does not exhaust the other signatures.

The exploratory full order-96 packing did not close in the initial node budgets. Neither a capped DFS nor a surviving mask placement is a counterexample. No reservation or PR.
