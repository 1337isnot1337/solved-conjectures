# A fixed tree at each edge count

This proves the lower bound in [the interval theorem](interval.md). Use $`q\ge240`$ and the notation there. Write
```math
 T=\max\{t_1,\min(t_2,t_3-d/2)\},\qquad b=3/10 .
```
Our tree has order $`n^{1-T}`$ edges. There are two choices of initial block Z.

* If $`d/2\ge t_3-t_2`$, set $`s=t_3-T`$. Use three positions in Z with rates $`(0,s,0)`$. In particular $`s\le d/2`$, $`T+s=t_3`$.
* Otherwise $`T=t_2`$. Set $`s=0`$ and use two positions of rates $`(0,0)`$.

In either case $`s\le t_3-t_1\lt 1/120`$. Follow Z by a block B of eleven positions, then a block X filling all but the last three positions Y. In B the first rate is b and the others zero. In X the first rate is $`1-T-2s-2b>0`$ and the others zero. In Y the rates are $`(b,s,0)`$. These rates sum to $`1-T`$.

We show that for any nondecreasing supermodular W on the r positions with empty weight zero, total $`\lambda`$ and increments at most one, there is an ordering with the following property. Denote the ordered positions by $`y_j`$, rates by $`a_j`$ and prefixes by $`S_i`$. Then
```math
 W(y_j\mid S_i)\le 1-\sum_{\ell=i+1}^j a_\ell
 \quad(0\le i\lt j\le r).
 \tag{1}
```
Here $`W(y\mid S)=W(S+y)-W(S)`$. This suffices by [the conditional sampling proof](embedding.md) with [the normalization used below the dense range](sparse.md). In detail, the corrected pointwise profile divided by $`\log n`$ has total $`\lambda+O_r(1/\log n)`$, with every increment at most $`1+O_r(1/\log n)`$. Scale to total $`\lambda`$ and mix in the modular profile $`\lambda |S|/r`$ with coefficient a sufficiently large constant times $`1/\log n`$. Its increments are bounded away from one, and $`1\le\lambda\le2`$, so this gives W as required at cost $`O_r(1/\log n)`$ per value. Inequality (1) gives the needed point probability bounds up to constant factors. Trimming prefixes, sampling and pruning thus embed the same tree in every host, with branching numbers comparable to $`n^{a_j}`$.

## Sufficient conditions for an order

We will arrange the following bounds.

1. For Z of size three with first position z, both other positions x have $`W(x\mid z)\le1-s`$.
2. Each position x after Z satisfies $`W(x\mid Z)\le83/120`$. Each x after B satisfies $`W(x\mid Z\cup B)\le b`$.
3. In the two-position case each y in Y has $`W(y\mid Z)\le T`$. In the three-position case the last two members y of Y have $`W(y\mid z)\le T`$ and $`W(y\mid Z)\le t_3`$. Its first member w has $`W(w\mid z)\le t_3`$ and $`W(w\mid Z)\le t_3+s`$.
4. For every y in Y we have $`W(y\mid V\setminus Y)\le1-b-s`$, where V is the full set. For either y in the final pair P we have $`W(y\mid V\setminus P)\le1-s`$.

To see sufficiency, intervals of zero rates need only the increment cap one. Within Z and Y use conditions 1 and 4. For an endpoint in B and prefix before B use condition 2 and $`83/120\le1-s-b`$. For an endpoint in X and prefix before X the cap in (1) is at least $`T+b+s`$ because of the rates still to come, so condition 2 suffices. For an endpoint in Y and prefix inside X or at its end use condition 4. For a prefix from the first position of B to its end use condition 2 since the cap is at least $`T+s+b`$. For prefixes before B use condition 3. In each case increments are nondecreasing in the conditioning set, so checking the longest prefix with the same cumulative rate suffices.

## Two selection facts

**Filling a block.** Over a current prefix S suppose every remaining singleton increment is at most $`\theta`$. Let $`c>\theta`$. If there are at least $`k(m+1)`$ remaining positions and $`c+(k-1)(c-\theta)\ge2`$, we can extend S by exactly m positions so that every remaining increment over the extended prefix is at most c.

Indeed, working with $`f(A)=W(S\cup A)-W(S)`$, start a union U empty. If the assertion fails, try an m-set A outside U and take a witness y outside A with $`f(y\mid A)>c`$. Adjoin A and y to U. If y was outside U the gain exceeds c. If y was inside U the gain is at least $`f(A+y)-f(y)>c-\theta`$ by supermodularity. The first gain and $`k-1`$ further gains would exceed two.

**Ending an order.** If eight positions are available outside Z and B with $`W(y\mid Z)\le T`$, choose Y among them meeting conditions 3 and 4. To prove this, put
```math
 L(A)=\lambda-W(V\setminus A),\qquad c=1-b-s>2/3.
```
Then L is nondecreasing and submodular. We first find three candidates whose increments in L over the other two are at most c. Three singletons of L at most c suffice. Otherwise at least six exceed c. Among six, find a triangle with its three pair values either all at least $`\lambda-c`$ or all less. Indeed at one vertex at least three pairs have the same colour, which gives this elementary triangle assertion. In the former case use the total $`\lambda`$. In the latter case even the increments over one of the others are below $`\lambda-2c\lt c`$. This gives the first part of condition 4. Of the three choose a final pair whose L-singletons are either both at most $`1-s`$ or both above it. In the former case use submodularity and in the latter use $`\lambda\le2(1-s)`$. This gives the second part.

## A large weight on a small set

Suppose some A on at most fifteen positions has weight above b. Start by taking positions with current increment above $`2/3`$ until none remain. There are at most two. Fill Z to its required size by the first selection fact with
```math
 \theta=2/3,\quad c=83/120,\quad m\le3,\quad k=54 .
```
This gives the first bound of condition 2. If Z has size three, it admits a first z satisfying condition 1. Indeed on the triple draw an arc to any other position of increment above $`1-s`$ over the tail. A directed path through three distinct positions would cost more than $`2(1-s)\ge\lambda`$. If all had outgoing arcs, following them would give such a path or a two-cycle with a third vertex pointing into it, also giving a path.

Now take positions with current increment above $`1/6`$ until none remain. At most eleven are taken. Fill B to size eleven by the same selection fact with
```math
 \theta=1/6,\quad c=3/10,\quad m\le11,\quad k=14 .
```
This gives the second bound of condition 2. Both uses have enough positions, since at most 216 and 168 positions respectively are required.

Over $`Z\cup A`$ the remaining increments sum to less than $`\lambda-b`$ by supermodularity. Hence outside $`A\cup Z\cup B`$ at least
```math
 q+1-15-3-11-(\lambda-b)/T\ge 3q/20-28\ge8
```
positions have increment at most T over Z. Use the ending selection fact and assign the other positions to X. This proves (1) in this case.

## All small sets have small weight

Every set of at most fifteen positions now weighs at most b. This gives conditions 1 and 2 for any choice of Z and B. Use the [closure argument](interval-ends.md) to choose Z and three further positions satisfying condition 3.

If eight or more positions outside Z have increment at most T over Z, choose Y anew among those eight by the ending selection fact, keeping Z. Otherwise retain the original three for Y. Outside Z and Y there are at least $`q-12`$ positions with increment above T over Z. Thus
```math
 \lambda-W(V\setminus Y)\le\lambda-(q-12)T\le24/q .
```
Both bounds of condition 4 follow by supermodularity, since each terminal increment in Y is at most this difference. In either case fill B and X from the unused positions. This completes (1) and the lower bound.
