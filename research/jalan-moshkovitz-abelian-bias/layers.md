# Labeling the outer walk

Here we supply the outer data for the [amplification proof](amplification.md). Fix the group $H$ of order $N>1$, $L=\lceil\log_2 N\rceil$, a sufficiently large prime $p$ as there and $\theta=p^{-6}$. The register sizes $e_i$ will be polynomial in $p$, with the lower bound specified below. All normalized transition operators use uniform measure. Write $J$ for the projection onto constants.

We need the following three properties on a common set $X$ of $O(L p^{O(1)})$ points.

1. For register $i$, there are $e_i$ permutations of $X$ whose average $A_i$ satisfies $`\|A_i-J\|\le\theta`$. For each starting point the $e_i$ images are distinct.
2. Each time layer partitions $X$ into blocks of a common size $h$. In one layer each vertex gets a label in $H$. We can translate the labels independently on every block in every layer. For **every** choice of translations the mean of each nontrivial character on each layer has absolute value at most $3\theta$.
3. For each scheduled step there is at most one directed labeled edge from any block of the preceding layer to any block of the next.

The second property provides freedom to prevent repeated group elements. The third makes a sequence of blocks informative enough to exploit that freedom.

## Blocks robust to arbitrary translations

Start with the [constant-bias set](construction.md) of bias at most $\rho<1$. We first form a list with bias at most $\theta$ by a short ordinary expander walk. Repeat the list as evenly as possible to the next square size $a_0^2$. Its character means have absolute value at most $1-c$ for a fixed $c>0$, since the original list accounts for at least a quarter of the positions. One can use $c=\sigma/1024$ with $\sigma$ as in that construction.

Use a fixed power $P$ of the [lazy square walk](lossless.md#regular-walks) on these indices with $`\|P-J\|\le c/8`$. If $D$ multiplies by the character of the label, then
```math
 \|PDP\|\le\|JDJ\|+2\|P-J\|\le1-3c/4.
```
On all labeled walks of $2r$ steps take the sums of the $2r+1$ visited labels. Their character mean is a matrix coefficient of $D(PD)^{2r}$ between unit constant vectors, bounded by $(1-3c/4)^r$. Thus $r=O(\log p)$ suffices, giving length $O(Lp^{O(1)})$. All choices can use rational upper bounds.

If the resulting length is $b$, take the least $a$ with $a^2\ge b/\theta$. Repeat the list evenly to size $a^2$. The extra incomplete repetition has weight at most $\theta$, so the new list has bias at most $2\theta$.

On this square take a power $P_0$ of the lazy square walk with $`\|P_0-J\|\le\theta`$, degree $h=p^{O(1)}$ a power of 16. Use one block of $h$ labels per starting vertex, namely the list entries at its labeled neighbors. For any nontrivial character let $f$ be its values on the square list. The mean of the **absolute values** of the block means is at most
```math
 \|P_0 f\|_2\le|\mathbb E f|+\theta\le3\theta.
```
Translating a block preserves the magnitude of its character sum. Any number of full copies of this block collection, partitioned and assigned in any order, therefore gives property 2.

## Permutations with distinct images

Use register sizes $h p^{24}\le e_i\le p^{O(1)}$. Put $E=\max_i e_i$. Take $T$ to be an elementary binary group of order the least power of two $B\ge16 h^2 E^4$. Set $X$ equal to the square of size $a^2$ times $T$. Since $h$ divides $B$, at each layer we can fit exactly $B/h$ full copies of the collection above.

Fix $i$. Distribute the $e_i$ symbols as evenly as possible over the $h$ labels of $P_0$, whose steps are permutations $\pi$ of the square. A symbol assigned to $\pi$ acts by
```math
 (x,z)\longmapsto(\pi x,z+v)
```
for a shift $v\in T$. For this $i$ take all shifts distinct. Within the symbols assigned to each fixed step label require absolute mean at most $\theta$ on every nontrivial character of $T$.

Here are details ensuring both requirements. In each batch of $b'$ symbols for one step label, choose shifts one at a time among the unused points. With $u=\theta/4$, minimize the sum over nontrivial characters $\psi$ and both signs of
```math
 \prod_{\text{choices in this batch}}(1\pm u\psi(v)).
```
Every factor is positive. The average factor over the entire group is one, so restricting to unused points gives inflation at most $(1-E/B)^{-1}$ per choice. Hence the final sum is at most $2B(1-E/B)^{-E}\le2B\exp(2)$. If a character mean in this batch exceeds $\theta$ in absolute value, one product has log to base $e$ at least $b'(u\theta-u^2)$ by $\ln(1+x)\ge x-x^2$ for $|x|\le1/2$. This contradicts the bound since $b'\ge p^{24}$ and $\log B=O(\log p)$. It suffices to check $p^{12}>100\lceil\log_2 B\rceil$ when choosing parameters. This is a polynomial-time greedy search over a group of size polynomial in $p$ using rational arithmetic.

The shifts give distinct images. On the trivial character space of $T$, the transition differs from $P_0$ in norm by at most $h/e_i$ due to rounding the counts. To ensure the sum of the two errors is at most $\theta$, choose $P_0$ above with $`\|P_0-J\|\le\theta/2`$. On each nontrivial character space it is a weighted average of permutations of the square, each multiplied by a batch mean of magnitude at most $\theta$. This proves property 1.

## Choosing the partitions

We use an elementary observation. On a graph of maximum degree $\Delta$ with a multiple of $h$ vertices and more than $(2\Delta+1)h$ vertices, one can partition into independent blocks of size $h$ in polynomial time. Begin with any partition. If $u$ has a neighbor in its block, swap it with a vertex in a different block having no neighbor of $u$ there and with no neighbor in the old block of $u$. The forbidden blocks cover at most $(\Delta+1)h$ vertices, and neighbors of the old block exclude at most another $\Delta h$. Each swap reduces the total number of internal edges.

Construct the partitions in time order. In each layer forbid two vertices in the same block if they have a common successor under the next scheduled step. Also, when a preceding layer exists, forbid two vertices in the same block if they are reached from the same preceding block. Omit the first condition at the last layer. This conflict graph has maximum degree at most $E^2+hE^2$ by the in-degree and out-degree bounds. The choice of $B$ permits the observation above. A preceding block has all its outgoing edges going to different vertices by the first condition and distinct images. The second condition puts those vertices in different blocks. This proves property 3. Assign the label blocks only after choosing these partitions.
