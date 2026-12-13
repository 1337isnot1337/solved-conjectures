# Dense interiors in a clustered blue buffer

**Status:** Structural partial for the ordinary Bollobás–Eldridge–Catlin graph-packing problem. Direct written audit only; no independent review, formal verification, priority claim, or unrestricted resolution.

Use the smooth blue core, order $Ls$, and red maximum degree $s$ hypotheses of the [uniform-red-reserve theorem](https://github.com/1337isnot1337/solved-conjectures/blob/718fd0fada0f42aeee43e19b6404a37a74e71c23/research/bec-uniform-red-buffer-reserve.md). In particular the blue core $U$ has $L$ clusters of size $s-h$ and $W$ has $Lh$ vertices, with the width range and sufficiently large $s$ as in that theorem. Let $T$ be its bound on the red degree into the reserve, holding for every red vertex.

Now partition $W$ into $M\ge T+1$ clusters $W_1,\ldots,W_M$ of sizes differing by at most one. Put $q=\lfloor Lh/M\rfloor$. Let $d$ be the maximum number of buffer neighbors outside a buffer vertex's own cluster; let $b$ be the maximum number of blue neighbors in $U$ of a buffer vertex. For each core slot $x$ let $A_j(x)=|N_B(x)\cap W_j|$. Let $`a_*`$ be the maximum of $A_j(x)$ over $j,x$, and let $`\alpha_*`$ be the maximum mean of $A_j$ across any one core cluster, taken over all $j$ and core clusters. A sufficient condition for packing is
```math
2s\alpha_*+6a_*\log s+T(b+2d)\lt q.
```
The degree of blue vertices **inside** their own buffer clusters is not charged in this inequality. In particular the buffer clusters can be cliques, while the buffer still has edges to the blue core or between its own clusters. At the minimum-width scale, one example regime is $T+1\le M\le2h$, $`\alpha_*\le1/16`$, $`a_*\le s/(100\log s)`$, and $b+2d\le s/(8T)$. There $q\ge s/2$ and the left side is less than $s/2$. When $M/h=1+o(1)$ and $L/s\to1$, the clique degrees can be $(1-o(1))s$, which exceeds the allowance from the preceding bound on the total buffer-internal degree.

## Fix the core and the red buffer classes

Choose the reserve $Z$ using the uniform-reserve proof and a good layout of the remaining independent red classes onto blue core clusters. With that layout frozen, use the conditional moment argument of the [average-attachment theorem](https://github.com/1337isnot1337/solved-conjectures/blob/d053a061c63d6cd6c90ded7c4b9d6a5b6dbfb506/research/bec-average-blue-buffer-attachment.md#a-moment-bound-after-imposing-the-core-packing), once for each pair $(z,j)$ with $z$ in $Z$. The weight function is $A_j$, its largest cluster mean is at most $`\alpha_*`$, and the common uniform bound for normalization is $`a_*`$. When $`a_*>0`$, that result shows the conditional probability the load
```math
\sum_{v\in N_R(z)\cap (V(R)\setminus Z)} A_j(f(v))
```
exceeds $`2s\alpha_*+6a_*\log s`$ is at most $s^{-6}$. Here the condition is that the core is packed, and all these tests are under the same law. There are at most $(Ls)^2=O(s^4)$ pairs and the union bound is less than one for large $s$. If $`a_*=0`$, every load is zero. In either case fix a core packing with the stated load bound for every pair.

The graph induced by the red reserve has maximum degree at most $T$. Equitably color it with $M$ colors by [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619). Match its independent classes $Z_j$ to the blue clusters by size. Choose any initial assignment within each pair. All blue edges inside one buffer cluster are harmless because their red preimages are in the same independent class.

## Switch inside a buffer cluster

If a collision remains, it touches some buffer cluster $W_j$. If the red pivot is $z$ in $Z_j$ at a blue cell $x$ in $W_j$, consider all swaps within this class as in the [deterministic local walk proof](https://github.com/1337isnot1337/solved-conjectures/blob/d64393ea776a225ec14de501bf03d097787c6a69/research/bec-mixed-list-degree-load-repair.md). Its first walk sum from $z$ into the possible cells of $W_j$ gets at most $`2s\alpha_*+6a_*\log s`$ from fixed core images and at most $Td$ from red reserve neighbors. A red neighbor of $z$ in the reserve is never in $Z_j$, so only blue edges into $W_j$ from other buffer clusters can contribute to the latter term. The second walk sum from $x$ into possible red sources in $Z_j$ gets at most $T(b+d)$ from its blue neighbors outside $W_j$, since all red vertices have at most $T$ red neighbors in the reserve. Its blue neighbors within $W_j$ contribute zero: their red preimages also lie in the independent class $Z_j$. The sum of the two walk bounds is less than $q$, no greater than the number of available swap partners. Thus a switch removes a collision without creating another anywhere. The same argument applies after each switch, since class membership and all core placements stay fixed. It terminates with a packing.

This complements the [single-buffer global-average theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0d1a540d4523fc8efe9f8cff321630489b149102/research/bec-global-average-buffer-attachment.md). It improves on that theorem when the buffer contains very dense clusters, not for arbitrary buffer structure. The smoothness of the blue core, balanced buffer sizes, and blockwise attachment certificate are still assumptions. The earlier comparisons with Lin–Yang, Kim–Liu and the unverified Kun announcement apply unchanged.
