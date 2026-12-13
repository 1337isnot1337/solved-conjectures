# The last two phases in uniformity seven

This continues [the seven-uniform argument](seven-first.md). For $`n^{57/11}\le e\le n^6`$ we obtain
```math
 \mathrm{un}_7(n,e)\asymp\min\{X K_3,K_1\},\qquad
 X=(e/n^5)^{1/2},\qquad K_j=(e/n^j)^{1/(7-j)} .
```
The crossover is at $`e=n^{37/7}`$. The [interval upper bound](interval-upper.md) applies since $`X K_3\ge K_2`$. The proof below uses four [exact linear real arithmetic checks](seven_finish.py) in the lower bound.

## The order we need

Write $`\lambda=\log_n(n^7/e)`$, $`H=1/\lambda=1/2+\delta`$, and scale the [normalized criterion](middle.md) by 60. Put
```math
 s=\min\{60\delta,5\},\quad T=15-s,\quad h=60\delta-s .
```
Thus $`3\le s\le5`$, $`h\ge0`$ and $`60H=30+s+h`$. Take rates
```math
 (0,s,0,15-s+h,s,s,0).
```
Their sum is $`60H-T`$. Multiplying by $`\lambda/60`$ gives branching exponents of sum $`1-\lambda T/60`$, as required.

Let w on seven points V be nondecreasing and supermodular with empty value zero and total at most 60. Write the order as $`z,b,d,t,u,a,c`$, with $`Z=\{z,b,d\}`$, $`F=Z+t`$ and $`R=\{a,c\}`$. We seek the following inequalities, with each entry an upper bound on the increment in the indicated column given the set in its row.
```math
 \begin{array}{c|cccc}
 & b,d & t & u & a,c\\ \hline
 \{z\} &30&15+s&15&T
 \\ Z & &15+2s&15+s&15
 \\ F & & &30&30-s
 \\ F+u & & & &30
 \end{array}
```
These are exactly the bounds for intervals starting at a positive rate when h is set to zero. Increasing h cannot tighten them since it increases the total cap and only one rate, by the same amount. Intervals with a positive rate can start at their first such rate by supermodularity. The zero-rate intervals use the given increment cap $`60H`$ in the embedding criterion. The selection argument for the displayed bounds does not need that cap.

## A large pair or triple

If some pair has weight above 30, use the [one-position fact](interval-select.md) after it at threshold 18 on the other five to complete it to Z. Order Z with z first by the same fact at threshold 30 within Z. This leaves total weight below 30 and all four increments over Z at most 18.

Take a point of greatest such increment for t if the maximum is above s. Then among the other three all increments over Z are at most 15 and at most one is above T since $`3T\ge30`$. Put a possible exception to T first as u. After F the remaining weight is below $`30-s`$. If the maximum is at most s, use the one-position fact at $`30-s`$ after Z to choose t and use the three others in any order. The last two increments over $`F+u`$ are below 30 in either case. This proves all the bounds.

Henceforth all pair weights are at most 30. A triple of weight at least 42 can be used as Z directly. The same argument applies since at most 18 remains.

## A four-set of weight above 40

Let Q be such a set and E its complement. Write $`w_L(A)=w(L\cup A)-w(L)`$ for conditioning on a set L. This weight is again nondecreasing and supermodular. Any order chosen with the conditioned weight on the remaining points gives upper bounds on the original increments there, even when some of L are inserted later.

If some $`v\in E`$ has $`w(v\mid Q)>15`$, the other two form a set L with
```math
 w(V)-w(V\setminus L)\lt5 .
```
Apply the **five-point check** below to $`w_L`$ on $`Q+v`$. The weight of Q is above 35, since $`w(L)\lt5`$. The increment of v over Q in this weight is above 15 and below 20. All pair weights are at most 35 since adjoining L costs less than 5. The check finds an order satisfying the table with two zero-weight placeholders. Insert L there in either order, since both points have full increment below 5, smaller than every bound.

Now assume that all points of E have increment at most 15 over Q. At least two have increment at most 10 since less than 20 remains. If there are distinct t and z in Q with
```math
 w(t\mid Q-t)\le15+2s,\qquad w(t\mid z)\le15+s,
```
take $`F=Q`$ and $`Z=Q-t`$. Put the two points of E passing at 10 last. This suffices since after Q less than 20 remains.

Otherwise apply the **four-point check** below to $`w_E`$ on Q. For every x in Q either its increment over the other three exceeds $`15+2s`$ or its increment over every other singleton exceeds $`15+s`$. These violations persist on conditioning. The check uses three placeholders for E. It omits the two bounds in the first column since the original pair weights are at most 30. Its only restriction on the placeholder positions is that if exactly two of the first three are placeholders, the fourth must be one too.

Here is why they can be filled. By the one-position fact after Q at threshold 10 on E, choose a first point v of E so that each other point has increment at most 10 over $`Q+v`$. Insert v at the earliest placeholder and the others in either order. The first cannot be in R and costs at most 15 given any earlier prefix. The second costs at most 10. The third always costs below 20, and costs at most 10 if the conditioning prefix misses the second. Thus its bounds hold at position three or four, using the latter observation for the prefix $`\{z\}`$. At position five or later the prefix Z must miss the second by the placeholder restriction. The two bounds over the longer prefixes are at least 25. This proves the table.

## Growth when all four-sets have weight at most 40

From any point grow a closure by adjoining points of increment above T until there are none. No such closure is all of V since $`6T\ge60`$. Choose a smallest one C. As before intersections of closed sets are closed. If all closures had size at least six then they would intersect pairwise, so C would lie in all of them. Starting outside C would then reach V. Hence $`|C|\le5`$.

* If $`C=\{z\}`$, apply the **singleton check** to $`w_C`$ on the remaining six points. Every singleton has weight at most T, and each triple at most 40 by the four-set bound. The output fills the six remaining positions.
* If $`|C|=2`$, use its generating point and the addition for z and b. The **pair check** applies to $`w_C`$ on the remaining five points since every singleton has weight at most T and the total is below $`60-T=45+s`$. For the first row of the table the original increments over z are at most those over C except at b, where the pair bound applies.
* Otherwise begin Z with the generating point and two successive additions. Its weight exceeds $`2T`$. Every outside point has increment below $`40-2T=10+2s\le15+s`$ over Z. Thus any choice of t meets its two bounds.

In the last case, if C has size three choose t by the one-position fact at $`30-s`$ after Z and u by the same fact at 30 after F. All four increments over Z are at most T. If C has size four put $`F=C`$ and use the other three in any order. All their increments over F are at most T and less than $`60-3T\le30`$ remains.

For size five take R outside C. Every point of C generates C by minimality. We can arrange the first three points so that some $`u\in C\setminus Z`$ has
```math
 w(u\mid z)\le15,\qquad w(u\mid Z)\le15+s.
```
Indeed, restrict growth to C at threshold 15. Its singleton closures are proper since $`4\cdot15=60`$. If one has size at least three, take its first three and use any point outside that closure in C for u. Otherwise each point has at most one neighbour with increment above 15 over it. Take such a neighbour first if present, then complete the two additions at threshold T. If both remaining points failed the second bound the weight would exceed $`2T+2(15+s)=60`$.

We can take the other point $`t\in C\setminus(Z+u)`$ to have increment above T over Z. Otherwise interchange it with u, since some addition above T is still possible and the low point passes both requirements for u. Now $`w(F)>3T\ge30`$. This gives the last bound for u, and both points of R have increments at most T over C. This concludes the argument.

## Exact checks

The [checker](seven_finish.py) uses a real variable for s over the closed interval from 3 to 5 and one real weight per subset. The elementary squares give supermodularity and nonnegative singletons give monotonicity. It tests the four conditions stated above, one per invocation of the internal check. In the singleton and pair cases the fixed prefix is represented by zeroes before the remaining positions. The other two cases allow the placeholders described above. They contribute no increment to the reduced weights.

For symmetry we label successive points by greatest increment given the already labelled points, breaking ties by greatest full increment. In the five-point check with distinguished v, only Q is relabelled. Positions two and three are interchangeable and so are the final two. The four-point, five-point, pair and singleton checks respectively require 198, 690, 60 and 180 orders. For every order the solver requires a strict violation. Z3 uses the table and cvc5 forms all intervals starting at positive rates. In the four-point case both omit just the first column. See the [reproduction notes](sources.md).
