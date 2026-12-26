# An eventual exact formula for the pair cap

For fixed $`4\le r\le k`$, consider $`r`$-uniform families on $`n`$ vertices in which the edges through any pair use at most $`k-2`$ other vertices. Write
```math
 d=k-1,\qquad p=r-1,\qquad n-1=ad+b,\qquad 0\le b\lt d,
 \qquad R=a\binom dp+\binom bp.
```
The [rounded bound](rounded.md) is $`nR/r`$. We give a **finite minimization independent of the size of $`n`$** for its exact correction at all sufficiently large orders. In particular the correction is eventually periodic in $`n`$. The constants can be very large. This is a written argument.

It gives the same maximum and describes all extremizers for the [clique problem](ranks.md) with $`i=2`$ and $`3\le s\le r`$ when $`D\ge\binom{k-2}{s-2}`$ and either $`s=3,D=k-2`$ or the support inequality in that note holds. This includes cases of [Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19) with no $`S(2,k,n)`$. Indeed every clique family in that range satisfies the pair cap. Conversely the $`s`$-shadow of **any** family satisfying the pair cap has pair degrees at most $`\binom{k-2}{s-2}`$ and makes every member a clique. Consequently an admissible host is optimal exactly when it contains the $`s`$-shadow of an optimal family.

For $`r=k`$ this is ordinary clique packing. [Caro and Yuster, Theorem 1.1](https://math.haifa.ac.il/raphy/papers/pack.pdf#page=2) already give the simpler answer at large orders, namely $`\lfloor an/k\rfloor`$ with one subtracted exactly when $`b=0`$ and $`k\nmid an`$. We use the [prescribed-leave strategy of decomposing the complement](https://arxiv.org/pdf/1905.12151v1#page=2). The point here for $`r\lt k`$ is to recover full blocks from links **even when global equality is impossible**.

## The finite minimization

Use the constants
```math
 M=2kd(b+1),\qquad
 B=M(M+1)\binom dp,\qquad
 L=b\binom{d-1}{p-1}+pB.
```
Take the following data, allowing $`X`$ to be empty.

* A set $`X`$ of at most $`B(1+L)`$ points, a simple graph $`J`$ on $`X`$, and a family $`F`$ of $`r`$-cliques of $`J`$ satisfying the pair cap. The family need not contain every clique.
* Integers $`0\le y_x\le L`$ for $`x\in X`$. When $`b=0`$ or $`b\ge p`$ require all $`y_x=0`$.

Put $`w=n-|X|`$. Keep exactly the data passing these tests.

1. $`h_x=(\deg_J(x)+y_x-b)/d`$ is a nonnegative integer for every $`x\in X`$.
2. $`k\mid an-\sum_x h_x`$.
3. If $`b\ge p`$, require $`b+1\mid w`$. If $`b\lt p`$, require $`bw-\sum_x y_x`$ even.

Minimize
```math
 \delta=\binom dp\sum_{x\in X}h_x+|X|\binom bp-r|F|.
```
Then for all sufficiently large $`n`$ the maximum is
```math
 \boxed{\frac{nR-\min\delta}{r}}.
```
Only congruences involving $`n`$ enter the tests. A common period is $`\mathop{\mathrm{lcm}}(1,\ldots,k)`$. It is even and divisible by $`b+1`$ and by $`kd`$ since consecutive integers are coprime. This preserves $`b`$ and $`a`$ modulo $`k`$. The [simpler divisibility tests](asymptotic.md) decide when the correction vanishes.

## Realization

Call the pairs outside the full $`k`$-blocks the leave. Use $`J`$ for its restriction to $`X`$. Let $`W`$ be the other $`w`$ points.

* For $`b\ge p`$, partition $`W`$ into short blocks of size $`b+1`$ and add their pairs to the leave.
* For $`b\lt p`$, add $`y_x`$ pairs from each $`x`$ to $`W`$, using different endpoints in $`W`$ for all of them. Set $`T=\sum_x y_x`$. Complete the leave on $`W`$ to total degree $`b`$ there. Indeed a graph on $`W`$ with $`(bw-T)/2`$ edges and minimum sum of squared degrees has internal degrees differing by at most one. Otherwise shifting an edge from the higher to the lower degree vertex reduces the sum. For large $`w`$ the edge count is feasible and we can assign the $`T`$ lower degrees to the chosen endpoints. This includes the regular case $`T=0`$.

The complement of the leave has degrees $`d(a-h_x)`$ on $`X`$ and $`da`$ on $`W`$. Their sum is divisible by $`kd`$. Its minimum degree is $`n-O_k(1)`$. By [Glock, Kühn, Lo and Osthus, Theorem 1.4](https://arxiv.org/pdf/1611.06827v3#page=3) it decomposes into complete graphs of order $`k`$ for large $`n`$. The threshold is uniform because the data have bounded size.

Take the $`r`$-sets in every full or short block, together with $`F`$. These parts use disjoint sets of pairs, so the cap holds. At a vertex of $`W`$ the degree is $`R`$. At $`x\in X`$ it is
$`(a-h_x)\binom dp+\deg_F(x)`$. Summation gives the stated count.

Here is a uniformly bounded initial choice. Let $`c`$ be the remainder of $`n`$ modulo $`M`$. Take $`|X|=c`$, $`J`$ complete, $`F`$ empty and every $`y_x=0`$. If $`c\ne0`$, then $`c-1\equiv b\pmod d`$ and $`a-h_x=(n-c)/d`$. Now $`an-ch_x=a(n-c)+c(a-h_x)`$ when $`c\ne0`$. Since $`M\mid n-c`$, all the tests hold, also when $`c=0`$. This gives $`\delta\le B`$.

## Recovering every optimum

Let $`E`$ be optimal. Each vertex $`v`$ has defect $`R-\deg_E(v)\ge0`$ by the [singleton bound](rounded.md#a-singleton-support-bound) in its link. The sum is at most $`B`$, by the preceding construction. Call a vertex good when its defect is zero. At most $`B`$ vertices are bad.

For any vertex $`x`$, at most $`L`$ pairs $`xz`$ have support smaller than $`k-2`$. Indeed a pair has degree at most $`\binom{d-1}{p-1}`$, with at least one unit lost for each such pair. The total loss is
```math
 (n-1)\binom{d-1}{p-1}-p\deg_E(x)
 \le b\binom{d-1}{p-1}+pB=L.
```

At a good vertex $`v`$, [equality for its link](residues.md) partitions the other points into $`a`$ groups of size $`d`$ and a remainder of size $`b`$. Its incident edges consist of $`v`$ and any $`p`$ points from one group or the remainder. Adjoin $`v`$ to the groups of size $`d`$ to form full blocks, and also to the remainder if $`b\ge p`$ to form a short block.

Every pair in such a full block uses **all** the other points of the block as support. Indeed the pair and any third point can be extended together with $`v`$ to an edge since $`4\le r\le k`$. The cap excludes every further point. Thus full blocks meeting in a pair coincide, no edge meeting a full block in two points can leave it, and optimality fills in every missing $`r`$-subset of a full block. Retain all distinct full blocks obtained this way. At every good vertex these are exactly its $`a`$ full blocks, since their pairs with the vertex have maximum support.

For $`b\ge p`$, two good vertices in a common short block specify the same short block. The pair together with its support recovers it from either vertex. Put into $`X`$ all bad vertices, and also every good vertex whose short block contains a bad vertex. There are at most $`BL`$ added vertices, since each has a pair of smaller support with a bad vertex. Every short block meeting a bad vertex is now inside $`X`$, and the other short blocks partition $`W`$. All cross pairs belong to full blocks. For $`b\lt p`$, take only the bad vertices for $`X`$. Each good vertex then has exactly $`b`$ uncovered pairs, lying in no edge.

Take $`J`$ to be the graph of pairs inside $`X`$ outside the retained full blocks. Let $`y_x`$ count the cross pairs from $`x`$ outside those blocks. These have empty support, so $`y_x\le L`$. Take $`F`$ to consist of the remaining edges after removing the full blocks' edges and the short blocks' edges on $`W`$. They are inside $`X`$ and all their pairs belong to $`J`$.

The number of full blocks through $`x`$ is $`(n-1-\deg_J(x)-y_x)/d\le a`$. Counting incidences of full blocks gives the second test. The partition into short blocks or the degree sum of the remaining uncovered graph on $`W`$ gives the third. This recovers admissible data and the same formula for the count. Thus all optimizers arise from minimizing data. For $`b\lt p`$ allow any choice of cross pairs and internal leave on $`W`$ with the stated degrees. For $`b\ge p`$ use any partition of $`W`$ into short blocks and their complete graphs as the internal leave, with no cross pairs. In either case any decomposition of the complement works.

## Verification boundary

[`StarExceptionalPairs`](StarExceptionalPairs.lean) verifies the defect sum and the bounds $`B,L,B(1+L)`$ given the defect hypothesis. [`StarGoodBlocks`](StarGoodBlocks.lean) recovers the partition at a good point, proves saturation and completion of full blocks, counts them and characterizes the deficient pairs. The [shadow transfer](StarShadowTransfer.lean) is also proved in Lean. The global minimization, the construction of the leave and the use of the large-order decomposition theorem above are written proofs.
