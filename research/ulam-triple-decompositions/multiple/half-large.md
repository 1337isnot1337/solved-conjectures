# One remaining column arrangement

The [rows](half-small.md) are chosen. Call a mark active if it contains its input's row. Every active mark is large.

## The first column

If $`u\le F/2`$, the pair marks already ensure the one-column conditions in every R, regardless of the A order.

Suppose $`u>F/2`$. A cannot have any large mark. Indeed its maximum at every positive size is at least u and the cost of a large mark exceeds $`F/2`$. Fix the A order with a heaviest position in column one. All other A singletons have weight at most $`v-u`$. Since $`v+\sum_R x_i\le C+u`$ by the matching projection bound, a failure in an R at one column can only involve column one. Thus we need a mate z of its row y with
```math
 w_i(yz)\lt C+q-u .
 \tag{1}
```

In J in the exceptional pair case, we also need z outside P. This is possible since the sum of weights on a forest of pairs in an R is at most F, by adjoining vertices outwards from roots using vanishing singleton weights. Take P and all pairs joining y to positions other than y outside P. Failure would force total weight at least $`x+(q-2)q>F`$ on this forest. J has no large mark by $`x>F/2`$.

If no mate works in another R, all q pairs through the row weigh at least q. By the same forest bound, $`u=C`$ and these pairs all weigh q. Consequently every j-set through the row weighs $`(j-1)q`$ by extending in any order. A nonempty j-set missing the row weighs at most $`(j-1)q`$ by adjoining the row. Thus $`M_i(j)=(j-1)q`$ and the system has no marks, since the cost at every marked size would exceed q. Every position has positive terminal increment since it belongs to a pair of weight q. If some pair weighs less than q take its endpoints as row and mate, preserving all the row conclusions. Otherwise the [link argument](half-links.md) applies.

## Loss from an active large mark

By (2) of the row proof, every large mark costs at least
```math
 B_0=F/2+12q/7-1>F/2 .
```
No system has two such marks, since adjoining the larger to the smaller gains at least the cost of the larger. For each b there is at most one system with such a mark of size $`b+1`$. Indeed two would imply
```math
 \sum_i M_i(b+1)\ge bC+D_b+2q>(b+1)C-D_{b+1}
```
by $`D_b+D_{b+1}>F>C`$.

If there are no active marks choose the first mates as above and finish arbitrarily. Otherwise take the smallest active mark T, in input i with size $`b+1`$. It forces a loss on **every** larger column set. For $`b'>b`$ we have $`M_i(b')\ge B_0`$, but every set of columns in i has weight at most $`F-B_0`$ by the row terminal increment. Thus for a failure in another system on $`b'`$ columns its mark would need cost at least
```math
 q+D_{b'}+2B_0-F\ge C+q-30q/7+24q/7-2>C ,
```
impossible by the increment cap. This leaves only T to arrange.

## Placing T

Fix all other orders respecting the one-column requirements. If i is A, its order is free since $`u\le F/2`$. In all cases where there is no requirement on the first mate in i, place the b nonrow positions of T on a b-set of columns minimizing the sum of the other weights. If a mate is required and some allowed mate lies outside T, use that mate and omit column one from the minimization, provided $`b\le q-2`$.

Writing $`m=w_i(T)`$, the total in (4) of [the main proof](half.md) is then at most
```math
 m+\frac{b}{b+1}((b+1)C-D_{b+1}-m)\lt bC+q .
```
Indeed we have at least $`b+1`$ available columns. Under uniform random ordering their expected successive increments are nondecreasing by exchangeability and supermodularity. Thus mean b-set weight is at most $`b/(b+1)`$ times the maximum on $`b+1`$ positions. The strict inequality uses $`m\le F\lt (b+1)q+bD_{b+1}`$.

In the remaining case put an allowed mate **inside** T in the first column. One exists even when $`b=q-1`$. If every internal mate failed (1), then adjoining $`b-1`$ of them to the row would force $`M_i(b)\ge(b-1)q>F/2`$ in this case, impossible for a large mark. Minimize the sum on b columns containing the first. Starting from that column, the same averaging with $`b-1`$ additional positions bounds the total by
```math
 m+\frac{b-1}b ((b+1)C-D_{b+1}-m)+\frac ub\lt bC+q .
```
Here u is the sum of the other inputs' first singleton weights, and $`m+u\le2F\lt C+bq+(b-1)D_{b+1}`$. This gives all the required strict inequalities.
