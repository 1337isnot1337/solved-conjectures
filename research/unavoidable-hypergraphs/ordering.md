# Ordering the positions of an edge

This lemma supplies the sequence of coordinates used to [embed a fixed tree of edges](embedding.md). The weights measure how much more likely particular vertex values become after other values are known.

## Lemma

Let V be a set of $`r\ge2`$ positions, put $`R=r-1`$, and let W be a nondecreasing supermodular set function on V with $`W(\varnothing)=0`$ and $`W(V)=R`$. Write
```math
 W(x\mid S)=W(S\cup\{x\})-W(S)\qquad(x\notin S).
```
Supermodularity means these increments are nondecreasing under inclusion of S. Fix $`\sigma\ge0`$ and set
```math
 a=\min\{1/r,\sigma\},\quad
 u_1=a,\quad u_2=\cdots=u_R=1,\quad u_r=\sigma .
```
The middle list may be empty. There is an order $`x_1,\ldots,x_r`$ of V such that, writing $`S_i=\{x_1,\ldots,x_i\}`$, we have
```math
 W(x_j\mid S_i)+\sum_{p=i+1}^j u_p\le R+\sigma
 \qquad(0\le i\lt j\le r).
 \tag{1}
```

## A large singleton

If $`\max_x W(\{x\})\ge 1-\sigma`$, choose each next position to maximize its increment over the current prefix. For $`i\lt j`$, all increments at steps i+1 through j are at least $`W(x_j\mid S_i)`$, since $`x_j`$ remained available. Hence
```math
 W(x_j\mid S_i)\le \frac{R-W(S_i)}{j-i}.
```

* For i zero and $`j\le R`$, use $`R/j\le R+1-j`$ and $`a\le\sigma`$. For i zero and j equal to r, use $`R/r\le1-a`$.
* For $`i\ge1`$ and j equal to r, we need an increment at most i. This follows from $`i(r-i)\ge R`$.
* For $`1\le i\lt j\le R`$, put $`d=j-i`$. The numerator is at most $`R-1+\sigma`$. We have $`d(R+\sigma-d)\ge R-1+\sigma`$ since $`(d-1)(R-1+\sigma-d)\ge0`$.

This proves (1) in the first case.

## Small singletons

Suppose now that every singleton weighs less than $`1-\sigma`$. This proves (1) for i zero in any order, since the full sum of the u's is $`a+R-1+\sigma`$. If $`R=1`$ the remaining condition is automatic. For $`R\ge2`$ it suffices to prove the stronger bounds
```math
 \begin{aligned}
 W(x_j\mid S_i)&\le R-j+i &&(1\le i\lt j\le R),
 \\ W(x_r\mid S_i)&\le i &&(1\le i\le R).
 \end{aligned}
 \tag{2}
```

Call x exceptional if $`W(V\setminus\{x\})\lt 1`$. Every other x has every increment at most $`R-1`$, by supermodularity. If two positions are exceptional, put them last. Until the penultimate step, each increment in (2) has an upper bound of one since the set after adjoining the position still omits an exceptional position. The same holds for either of the last two positions when $`i\le R-1`$. The very last increment is at most R. Thus (2) holds.

### Choosing a first position

With at most one exceptional position, choose $`x_1`$ so that at least two remaining y have $`W(y\mid S_1)\le1`$. If there is an exceptional position, arrange to take it first or second, with increment at most $`R-1`$ if second.

First suppose there is no exceptional position. Draw an arc from x to y when $`W(y\mid\{x\})>1`$. No vertex can reach all the others along arcs. Otherwise list the vertices starting there, placing each subsequent vertex after some in-neighbour. The last R increments each exceed one, contradicting the total weight. If the desired first position did not exist, each outdegree would be at least $`R-1`$. Each vertex would then reach exactly $`r-1`$ vertices counting itself. Take such a reachable set U. It has no outgoing arcs, so each vertex in U must have arcs to all the others in U. The sole vertex outside U has an arc into U, and hence reaches everything. This contradiction proves the choice is possible.

Now suppose x is the unique exceptional position. If all $`W(y\mid\{x\})\le1`$ for $`y\ne x`$, start with x. Otherwise, since
```math
 \sum_{y\ne x} W(y\mid\{x\})\le R-W(\{x\}),
```
some z different from x satisfies
```math
 W(z\mid\{x\})\le 1-\frac{W(\{x\})}{R-1}.
```
Take z first and x second. All positions other than these two have increment below one over z, since the resulting pair omits x. Furthermore
```math
 W(x\mid\{z\})\le W(\{x,z\})\le 1+W(\{x\})(1-1/(R-1))\le R-1 .
```
If R is two this gives the second required position of increment at most one. For larger R there are already at least two other such positions.

### Ordering the remaining positions

At each step $`p=2,\ldots,r`$, give every remaining y the score
```math
 C_p(y)=\max_{1\le l\lt p}\{W(y\mid S_l)-l\}.
```
If there is a positive score take a maximizer. Otherwise take any remaining position. The prescribed second choice in the preceding paragraph is allowed by this rule, since only x could have a positive score in that case.

Suppose a bound in the first line of (2) fails at i,j. The case $`j=i+1`$ is excluded by the increment bound $`R-1`$ for all steps after the first. Thus $`d=j-i\ge2`$. Put $`c=R-j\ge0`$. From step i+1 through step j, position $`x_j`$ is available with score greater than c. Each of the d selected positions therefore has increment over its preceding prefix greater than $`c+1`$. At step j the increment is greater than $`c+i`$. Their sum exceeds
```math
 (d-1)(c+1)+c+i=R-1+(d-1)c.
```
For $`c\ge1`$ this contradicts the total weight.

It remains that $`j=R`$ and $`c=0`$. We need just one more unit in the preceding lower bound.

* If $`i=1`$, the R−1 choices in positions 2 through R include at least one of the two y with $`W(y\mid S_1)\le1`$. Its positive score must come from some $`l\ge2`$, so its increment exceeds two.
* If $`i\ge2`$ and a positive score existed at step two, the second increment exceeds one and precedes the d increments counted above.
* If $`i\ge2`$ and no positive score existed at step two, every positive score must come from $`l\ge2`$. In particular the first of the d increments exceeds two, and it is distinct from the last.

In each case the total exceeds R, as required for a contradiction. This proves the first line of (2). For the second, a violation with $`i\le R-1`$ would give the last position a positive score at step R. The position chosen there would also have positive score, contradicting the first line at $`j=R`$. The case $`i=R`$ follows from the total weight. This proves the lemma.
