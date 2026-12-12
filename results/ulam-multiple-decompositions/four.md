# Three systems of four-sets

We prove
```math
 U_3(n,4)\asymp n^{9/4}/(\log n)^{3/4}.
```
The [examples](examples.md) give the lower bound. For the upper bound put
```math
 L=\log n,\quad t=(m/n)^{1/3},\quad
 t_*=(n^5 L)^{1/8},\quad m_*=n t_*^3.
```
Thus $`m_*^3/n^8=t_*L`$ and $`m_* /(t_*L)=n^{9/4}/L^{3/4}`$.

Again delete a largest common piece at each step, and count steps by starting edge counts. Above $`m_*`$ the expected overlap $`\ge m^3/n^8`$ suffices by a geometric sum. Below $`n^2`$ use single edges. For $`n^2\le m\le m_*/L^2`$ use [Theorem 1.1(ii) of Bucić, Draganić, Sudakov and Tran](https://arxiv.org/pdf/2011.12944v2#page=2), giving deletions of order at least
```math
 \min\{(m/n^2)^{3/4},(m/n)^{1/3}\}.
```
Summing dyadically gives a cost
$`O(n^{3/2}(m_*/L^2)^{1/4}+n^{1/3}(m_*/L^2)^{2/3})=O(m_* /(t_*L))`$.

It remains to show for $`m_*/L^2\le m\le m_*`$ that some common piece has size $`\gg h/W`$, where
```math
 h=tL,\qquad W=1+\log(tL n^8/m^3)=1+8\log(t_*/t).
```
Indeed the dyadic cost at $`m\asymp 2^{-j}m_*`$ is then $`O((j+1)2^{-2j/3} m_* /(t_*L))`$.

## Weights in units of one eighth

Suppose on a sequence the largest common piece is $`o(h/W)`$. Both h and the random overlap scale $`m^3/n^8`$ are $`n^{5/8+o(1)}`$. We may pass to subsequences. The [one-concentration and limiting profile arguments](projections.md) apply before their projection estimates (3). Use a cover of size $`O(h)`$ in A from a maximal matching, and call the other inputs B and C. In each, pass to a partite subgraph with a constant proportion of the edges. There is no need for a designated low endpoint in this step.

Multiply the limiting profiles by eight and call them weights. Write $`w_i(S)`$ for the weight of a set of positions. For each sufficiently small fixed $`\epsilon>0`$, in each H a positive proportion of the tuples satisfy simultaneously
```math
 m n^{-|S|+w_H(S)/8-\epsilon}
 \le\deg_H(x_S)\le m n^{-|S|+w_H(S)/8+\epsilon}
 \tag{1}
```
for all S, by taking a smaller tolerance first. Call these tuples selected. These nondecreasing supermodular weights start at zero and end at nine. Each increment is at most eight by the point probability bound. Singleton weights in B and C vanish. Write
```math
 u=\max w_A(\text{singleton}),\qquad v=\max w_A(\text{pair}).
```
We have $`3\le u\le8`$, the lower bound by the cover of A and (1). Fix one position of weight u. Give the names B and C in either order and let x and z denote their respective largest pair weights. We have
```math
 v+x+z\le8+u,\qquad u+\min(x,z)\le8.
 \tag{2}
```
Moreover if $`u+x>8`$, then $`v\le8`$. All assertions are symmetric in B and C.

For the first bound of (2), project onto a pair of maximum weight in each input. The selected tuples have matchings of size $`\gg n^{1-u/8-\epsilon}`$ by their maximum degree. Take matching projections, identify them and lift by random maps of the remaining two classes as at the end of the [projection argument](projections.md). Relative to $`m^3/n^8`$ the gain is at least
$`\gg n^{1-u/8-2+(v+x+z)/8-4\epsilon}`$.
The exponent cannot stay positive as $`\epsilon`$ decreases to zero.

For the second bound, take one position in each system, the fixed one in A and one endpoint of a maximizing pair in B and in C. In a system with chosen singleton weight s, at most $`O(n^{1-s/8+\epsilon})`$ points occur there in selected tuples by (1). Choose one carrying at least $`\gg m n^{-1+s/8-\epsilon}`$ selected tuples. In its link, if a pair containing that position has weight w, the other position uses at most $`n^{1-(w-s)/8+2\epsilon}`$ values on these tuples. This follows by dividing the upper degree at the point by the lower pair degree in (1).

Identify the three chosen points. Align the indicated small classes in B and C uniformly after padding to the larger size. Use uniform bijections on n for everything else, as in the one-concentration argument. The gain relative to $`m^3/n^8`$ is at least
$`\gg n^{-1+(u+\min(x,z))/8-5\epsilon}`$.
This proves (2). If $`v>8`$, a pair of weight v must include the fixed position of A, since $`u+v>9`$. Applying the same calculation with A and B as the two small classes gives $`u+\min(v-u,x)\le8`$, proving the additional assertion.

## Arranging the rows

Take a minimum-weight singleton as the row in A. Its weight is at most $`9/4\lt3`$ by supermodularity. We want to put one position in each of B and C in the row, and align the remaining three columns in each, so that for every input i and every nonempty set S of b columns,
```math
 w_i(S\cup\{\text{row}\})+\sum_{\ell\ne i}w_\ell(S)\lt8(b+1)-5.
 \tag{3}
```
The right sides for b one, two and three are 11, 19 and 27. With (3) the [witness count](matching.md) from its last section applies verbatim with weights divided by eight. Choose the tolerance in (1) much smaller than all strict exponent margins. At b zero all row degrees are $`o(m/h)`$ by the singleton bounds. We obtain $`\gg h`$ common edges, a contradiction.

First choose a row of B minimizing the weight of its complementary triple. This weight is at most six. Indeed the average increments in a uniformly ordered set of positions are nondecreasing, the first is zero and the total is nine. It is also at most $`9-x`$, by choosing as row an endpoint of a pair of weight x and using supermodularity and zero singleton weights. Thus the three nonrow pairs weigh at most
$`x'=\min(x,9-x)\le9/2`$.
Their mean weight is at most three, by averaging increments within the complementary triple. Make the same choice with bounds $`z'=\min(z,9-z)`$ in C. This already gives (3) at b three.

### A single column

For b one there is no restriction for the row of A. In B there can be a restriction only if $`u+x\ge11`$. Only the column of the fixed heaviest position in A can cause trouble since every other singleton weighs at most $`v-u`$ and $`v-u+x\le8`$. So we need one mate of the row in B with pair weight strictly below $`11-u`$.

If there is no such mate then all three pairs at this row have weight at least three. Their weights sum to at most nine by supermodularity. Thus $`u=8`$ and all three weights are three. No other pair can have weight greater than three, since the weights on the edges of any spanning tree of the four positions sum to at most nine. This last fact follows by adding one new position at a time along the tree. If some other pair has weight below three, switch to one of its endpoints as row and use the other as mate. This retains the complementary triple bound of six since each position belongs to a pair of weight three.

The only exception is $`u=8`$ with **every** pair in B of weight three. We treat it in [the link argument](four-links.md). The same reasoning applies to C.

### Two columns

In (3) at b two the row of A already works, since $`9+x+z\le17`$. A triple in B can cause a restriction only if its weight is at least $`19-v-z'`$. There is at most one such triple. Two distinct triples have sum of weights at most $`9+x`$. But
```math
 2v+2z'+x\lt29 .
```
For $`v\le8`$ the left side is at most $`16+8+9/2`$ by (2). For $`v>8`$ we have $`z\le8-u`$ and the left side is at most $`(9+8-u)+(8+u)=25`$. This proves uniqueness. The same holds for C.

An input cannot have both kinds of restrictions. Indeed for B this would require $`u+x\ge11`$ and $`v+z'\ge10`$ since a triple weighs at most nine. By (2) these imply $`11-u\le x\le u-2`$, hence $`u\ge13/2`$. But then $`v\le8`$ and $`z\le8-u\le3/2`$, a contradiction.

Call an input restricted at two columns if its one possible troublesome triple exists and includes its chosen row. Fix the ordering of A, and fix all unrestricted column orders, respecting the single-column requirements. If only B is restricted at two columns, some pair of columns S has $`w_A(S)+w_C(S)\le9`$. Indeed the mean in A is at most six by averaging increments on its three columns, and the mean in C is at most three. Place the two mates from the troublesome triple there. The same works for C alone.

If both are restricted, then $`v+x'\ge10`$ and $`v+z'\ge10`$, hence $`v+u\ge12`$ by (2). Some pair of columns in A has weight strictly below $`11/2`$. When $`u>7/2`$, take the two avoiding the fixed heaviest position, of weight at most $`9-u`$ together. Otherwise $`v\ge17/2`$ and any column pair different from a fixed maximizing pair has weight at most $`9+u-v\le4`$ by supermodularity. Place both sets of troublesome mates on the chosen pair of columns. Then each left side in (3) is strictly below $`9+11/2+9/2=19`$. This finishes all ordinary cases.
