# An asymmetric branching order

This is the ordering lemma for [the sparser deletion estimate](strip-cost.md). We give the parameters explicitly, including the small spare power needed when summing costs below the transition.

Let $`r=R+1\ge5`$, and put
```math
 N=r+\Delta,\qquad U=N-1,\qquad C=1+v,\qquad
 a=\frac{1+\Delta-v}{R-3},\qquad T=U+C .
```
Assume
```math
 0\le\Delta\le 1/(4r),\qquad
 (1+2\Delta)/(R-1)\le v\le 1+\Delta.
```
In particular $`\Delta\le v`$, $`RC\ge T`$, $`0\le a\lt 1`$ and $`2a\le C`$. The last inequality follows from $`(R-1)v\ge1+2\Delta`$ and $`R\ge4`$. We use
```math
 L=1+\Delta-(R-2)v\le\min\{a,1\}.
```
Indeed $`(R-3)(L-a)=(R-4)(1+\Delta)-((R-3)(R-2)-1)v\le0`$ by the lower bound on v. The rates are
```math
 b_1=b_r=0,\quad b_2=b_R=1,\quad
 b_3=\cdots=b_{R-1}=1+a .
```
Their sum is $`N-C`$.

Let W be a nondecreasing supermodular function on subsets of r positions V with $`W(\varnothing)=0`$ and $`W(V)=T`$. Write $`W(y\mid S)=W(S+y)-W(S)`$, using juxtaposition for sets of positions. There is an ordering with prefixes $`S_i`$ and successive positions $`x_j`$ satisfying
```math
 W(x_j\mid S_i)+\sum_{p=i+1}^j b_p\le N
 \tag{1}
```
for $`0\le i\lt j\le r`$ whenever the sum of rates in (1) is positive. Equivalently, with
```math
 P_i=\sum_{p\le i}b_p,\qquad Q_j=\sum_{p> j} b_p,
```
the required increment is at most $`C+P_i+Q_j`$. For $`1\le i\le R-1`$ we have $`P_i=i-1+(i-2)_+a`$, and for $`2\le j\le R`$ we have $`Q_j\ge R-j`$. Swapping the last two positions never changes validity.

## A large initial weight

Suppose some singleton has weight at least C. First consider the order always taking a largest remaining increment. Every earlier choice while a position waits has increment at least its increment at the start of the wait. Thus
```math
 W(x_j\mid S_i)\le (T-W(S_i))/(j-i).
```
For $`i=0`$ and $`2\le j\le R`$, use $`j(C+R-j)\ge T`$, by the endpoints of the concave quadratic. For positive i, $`j\le R`$ and $`d=j-i\ge2`$, use $`d(C+R-1-d)\ge U`$, again by the endpoints 2 and $`R-1`$. The final position follows by the same bounds with larger denominator. For one step the required cap is U at steps 2 and R, and $`U-a`$ in the interior.

Write x for the first choice. In the residual function $`F(S)=W(S+x)-W(x)`$ on $`V'=V\setminus\{x\}`$, the total is at most U. If any singleton there exceeds C, the second choice leaves total at most $`U-C`$, which takes care of the interior caps. If every $`F(V'\setminus\{y\})\ge a`$, those caps also hold by supermodularity.

Otherwise take y with $`F(V'\setminus\{y\})\lt a`$ and with every residual singleton at most C. Keep x first and put y last. Between them take minimum successive increments of $`F(S+y)`$. These are nondecreasing. Hence for each prefix of length i after x has been chosen,
```math
 W(y\mid S_i)\le F((S_i\setminus\{x\})+y)
 \le C+(U-C)(i-1)/(R-1)\le C+i-1 .
```
All other residual increments before y are below a. Original singleton weights outside x are at most C. This proves (1).

## A scheduling estimate for small singletons

Assume henceforth every singleton weighs less than C, covering $`i=0`$. Call a position x exceptional if
$`W(V\setminus\{x\})\lt C+a`$.
All increments of a nonexceptional position are at most $`U-a`$.

Write z for the first choice and draw an arc from z to y if $`W(y\mid z)>C`$. At step p from two onwards take a remaining position y maximizing
```math
 \max_{1\le l\lt p}\{ W(y\mid S_l)-C-P_l\}.
```
Ties are free. In a specified variant we prescribe the second position and begin the rule at step three, requiring that z have no arc to any position other than that second choice. We analyze orders in which step two has increment at most U and every position from step three onwards is nonexceptional. We may assume that z has at most $`R-2`$ outgoing arcs.

There is no failure in one step. A failure with $`j=r`$ and $`i\le R-1`$ would force a positive score at step R, hence a failure at $`j=R`$ as well. Suppose then (1) fails with $`1\le i\lt j\le R`$, $`d=j-i\ge2`$, and put $`c=R-j`$. In the variant with second position prescribed we must have $`i\ge2`$ by the arc requirement. At steps $`i+1,\ldots,j`$ the eventual position $`x_j`$ is available with score above c. Thus each selected increment exceeds $`C+c`$, with the last above $`C+c+P_i`$. Their sum exceeds
```math
 d(C+c)+P_i=T-B,\qquad
 B=2+\Delta-(d-1)(v+c)-(i-2)_+ a .
```
Here $`B\lt2`$. Each of the first $`d-1`$ steps with score obtained from an index $`l\ge2`$ adds at least one more unit to this strict lower bound. An earlier choice with positive score adds more than C. The prefix weight and all these extra amounts must fit in the budget B.

* If $`c\ge1`$, the only possibility is $`c=1,d=2`$, with budget $`1+\Delta-v\le1`$. For $`i\ge2`$ the first scored choice comes from $`l\ge2`$ or an arc was available at step two, both impossible. Thus $`i=1,R=4`$. Here $`B=a`$, and the failure requires two increments over z above $`C+1`$ (the first chosen score and the waiting position's score).
* Let $`c=0`$. For $`i\ge3`$, if an arc is used among the first $`d-1`$ steps then it was available at steps two and three, giving two earlier positive choices. In the prescribed variant no such arc is available. If no arc is used, any earlier positive choice together with the extra unit exceeds the budget. Without an earlier positive choice, all positive scores after i must use indices at least i. The first then adds at least two units, also impossible.
* For $`c=0,i=2`$, if step two had no positive score among the positions still to be used, and no arc was used at step two, each of the first $`d-1`$ steps adds a unit. This applies also to a prescribed second choice with no arcs remaining, irrespective of its own score. Hence $`d=2,R=4`$, and $`W(S_2)\lt B-1=a`$. The last position t then has terminal increment $`W(t\mid V\setminus\{t\})\lt a`$. This failure requires a positive score from prefix two at step three.
* In the remaining case $`c=0,i=2`$, the ordinary second choice had positive score. The first $`d-1`$ scored choices after it must all come from arcs by the budget. So there were exactly $`R-2`$ arcs from z and all have been used before step R. For $`c=0,i=1`$, there must likewise be exactly $`R-2`$ arcs, as two extra units are impossible.

In this last bullet, at least $`(R-1)C+1`$ is spent after z through step R. More precisely, all $`R-2`$ arc positions are charged their increments over z, and the one remaining choice is charged at least $`C+1`$. In the case $`i=2`$ this is the last scored choice, and in the case $`i=1`$ it is the one nonarc choice. Consequently the last position t of the whole order has terminal increment below L, $`W(z)\lt L`$ and every arc endpoint y satisfies $`W(zy)\lt C+L`$. These strict bounds follow by subtracting the other charges from T.

## No exceptional positions

Some position has at most $`R-2`$ outgoing arcs. Indeed no position can reach all others since such a listing along arcs would cost more than $`RC\ge T`$. If every position had at least $`R-1`$ outgoing arcs, each reachable set including its start would have size R. It would have no outgoing arcs, so its members would point to all others in the set. The sole outside position would reach all positions, impossible.

If every terminal increment is at least a, start at such a position. The failures above are impossible. In the first bullet the unused terminal position would have increment below $`B=a`$, too.

Otherwise start with a position z of terminal increment below a. Its outgoing arcs go to positions of weight above $`C-a\ge a`$, since $`W(zy)\le W(y)+W(z\mid V\setminus\{z\})`$. If z has $`R-1`$ such arcs, take one of their endpoints y first instead. It has no arc to z nor to the position unreachable from z. Its weight at least a precludes every failure in the scheduling estimate. The same holds for any first choice of weight at least a with at most $`R-2`$ outgoing arcs.

If z has between one and $`R-2`$ arcs, run the ordinary rule. The first bullet is impossible since all increments over z are below $`C+a`$. The only possible failure is the last bullet. Take any arc endpoint y first instead. It has weight above $`C-a`$ and has no arc to z or to t, whose terminal increments are below a. This suffices.

If z has no arcs, choose a second position maximizing the pair weight with z. Only the third bullet could apply. In that event every pair with z weighs less than a. Use the terminal position t of that failure second instead. For every other y,
$`W(zty)\le W(zy)+W(t\mid V\setminus\{t\})\lt2a\le C`$.
Thus there is no positive score at step three and the order can be completed.

## Exceptional positions

If two exceptional positions have a common outside position with no arc to either, take that outside position first and those two last. Every required increment uses a set omitting at least one of the exceptions, hence is below $`C+a`$. Only $`i=1`$ with one of the last two positions needs the sharper cap C, and this holds by construction. This case always applies with three or more exceptions. Choose an ordinary position first if possible, otherwise any position. Two arcs from it to exceptions would give a triple of weight above $`2C`$ still missing an exception.

If exactly two exceptions x,y remain and no such outside position exists, at least two outside positions point to the same one, say x. The two corresponding pairs have union omitting y. Thus $`2C-W(x)\lt C+a`$, so $`W(x)>C-a\ge a`$. Put x first and y second. All other increments over x are below C since the pairs omit y. Moreover $`W(y\mid x)\le U`$, by adding this increment to a pair through x of weight above C. The prescribed variant of the scheduling estimate now applies, and $`W(xy)\ge a`$ precludes its only possible failure.

Finally let x be the only exception. On $`V\setminus\{x\}`$ the total weight is below $`C+a\lt2C`$. There is a position z with no outgoing arc on this set. Otherwise two arcs could be followed through three distinct positions or there would be two disjoint directed two-cycles, both costing more than $`2C`$. In detail, if a two-cycle is reached, an arc entering it from outside already gives such a path, and if none enters it the other positions have all their choices outside the cycle.

Try z first and x second. If $`W(x\mid z)>U`$, swap these choices. The new second increment is at most U since z is nonexceptional, the pair has weight greater than U, and all remaining increments over x are below C by the total bound. This works. Otherwise the prescribed variant works except possibly when $`R=4`$ and $`W(zx)\lt a`$. Prefer a possible z with $`W(zx)\ge a`$ if one exists.

In the outstanding case every position with no outgoing arc outside x makes a pair of weight below a with x. Among positions outside x there is at most one unordered pair of weight above C. Disjoint such pairs are impossible. Intersecting ones would have a common position w with $`W(w)>C-a\ge a`$, which would have no outgoing arc outside x and would have $`W(wx)\ge a`$. Thus at least two positions have no outgoing arc outside x.

If our attempted order fails, its terminal position t has terminal increment below a. It also has no outgoing arc outside x. Any endpoint w of such an arc would have weight above $`C-a`$, impossible as just seen. Choose a different position z with no outgoing arc outside x, and start with z,t,x in that order. Now $`W(ztx)\lt2a\le C`$. For the last two positions the bounds over z follow from the arc condition and over z,t from omitting x, since $`C+a\le C+1`$. Over z,t,x the bound is U since both positions are nonexceptional. This completes the ordering lemma.
