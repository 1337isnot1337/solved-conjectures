# Two trees near the transition

Continue with [the sparse estimate](two-sparse.md) for $`q\ge6`$, here with $`0\le x\le x_0`$. Take
```math
 a=q-1-1/(8q),\qquad b=(C-T-a)/(q-2),\qquad s=(q-2+\eta)x .
```
We prove the two order assertions below. A suitable order has every increment bounded by T plus the total rate outside the interval as in (2) there.

* If the largest singleton weight is at most $`C-a`$, the rates are $`a,0,b,\ldots,b,0`$.
* If the largest singleton weight is at least $`C-a`$ or at most s, the rates are $`0,a,b,\ldots,b,0`$.

Each list has $`q-2`$ copies of b. We use
```math
 q-2\le b\le a,\quad 2b\ge a+G,\quad
 E=Z-C+a=T+G+a\le2T\le C-a,\quad
 (q-2)(T-s)\ge a+G .
 \tag{1}
```
Indeed $`x_0\le151/100`$ and $`b=q-1-(2-1/(8q)+(1-\eta)x)/(q-2)`$. For the last inequality check the endpoint $`x=x_0`$, where $`T-s=x_0(1-(q+1)\eta)`$. Substituting $`(q-2)x_0=q+(q-1)\eta x_0`$, the required comparison is $`q(q-2)\eta x_0\le 1/(8q)`$, which holds. In particular $`s\lt T`$.

Call y exceptional if $`W(V\setminus\{y\})\lt E`$. Every other position has all increments at most $`C-a`$.

## The first tree

When there are no exceptions put the two largest singletons first and then maximize successive increments. Each interval from prefix zero through position j has final singleton at most $`Z/j`$, since all previous choices have increments at least that singleton. For $`3\le j\le q`$ use
$`j(T+(q-j)b)\ge Z`$
by the endpoints. At q this is $`qT\ge Z`$, and at three use $`3(q+(q-3)(q-2))\ge q^2+151/100`$. The same holds at the final position by the bound at q with a larger denominator. The initial two singleton bounds are our hypothesis.

For positive prefixes it suffices to check prefixes of length at least two, since the second rate is zero. Here any greedy continuation works when all exceptions are in the first two slots. The one-step caps follow directly, and for $`2\le d\le q-2`$ use
```math
 d(C-db)\ge Z+a\qquad\text{except at }(q,d)=(6,2)\text{ where we use }d(C-db)\ge Z .
 \tag{2}
```
Indeed at $`d=2,q-2`$ the respective differences on subtracting $`Z+a`$ are
$`(q-6)b-G`$ and $`(q-4)(T+a)-(q-2)b-G`$,
by substitution. At the exceptional endpoint the difference is $`-G`$, which exceeds $`-a`$. For $`q=6,d=3`$ it equals $`T+a-b-G>0`$. All other endpoints give positive differences by (1), so concavity proves (2). At the last position use the preceding length bound with a larger denominator.

For one exception put it first, with a largest other singleton second. All remaining singleton weights are at most T since the total omitting the exception is below $`2T`$. With two exceptions put both first if no outside singleton exceeds T. Either start admits the greedy continuation.

In all remaining cases we can put two exceptions last. If there is a singleton above T, it is unique in these cases, since two would form a pair omitting an exception. Put it first, choose two other exceptions last, and fill the middle arbitrarily. Every singleton other than the first weighs at most T. Every required increment over a nonempty prefix, on an interval with positive rate, uses a set still missing an exception and has the first weight subtracted, so is at most $`E-T\le T`$. If all singletons are at most T, there are at least three exceptions. Choose the first pair leaving at least three exceptions, then choose two of those with increments at most T over the first pair to place last. Two positions of higher increment would already cost over $`2T`$ while omitting an exception. All nonempty-prefix bounds outside the final two positions follow from $`E\le T+a+b`$ whenever the rate sum on the interval is positive. For the final pair use the choice over prefix two and the same comparison from prefix three onwards.

## The second tree with a large singleton

Put a singleton of weight at least $`C-a`$ first and a largest remaining increment second. The residual after step one is at most $`E\le2T`$, giving the step two cap $`C-a`$ and leaving every other increment over prefix one at most T. Greedily continue, using (2) for intervals after step two and the residual bound for single steps.

## The second tree with small singletons

Now assume all singleton weights are at most s. Give an arc from z to y when $`W(y\mid z)>T`$. Use the score rule from the [sparse estimate](two-sparse.md), starting at step two unless a second choice is prescribed.

### No exceptions

Choose z with at least two other positions of increment at most T over z. Such a position exists. No vertex can reach all others along arcs since $`qT\ge Z`$. If all outdegrees were at least $`q-1`$, a reachable set including its start would have exactly q vertices, each pointing to all others in the set. The outside vertex would reach all positions.

For the score run in (4) of the sparse estimate, a failure needs at least two steps. If the run starts at step three or later, use (2). When the run starts at step two, for $`2\le d\le q-2`$ we have
```math
 d(C-a-(d-1)b)\ge Z .
```
At the endpoints the surpluses are $`(q-4)b-a-G`$ and $`(q-4)T-a-G`$. This leaves a run from step two through q. Its positive scores include one chosen position of increment at most T over z, which therefore costs more than $`T+a`$. The terminal increment of the last position t would be below
```math
 Z-(q-1)T-a=q-a-(q-2-(q-1)\eta)x .
```
If such a failure occurs, start with t instead. Every increment over t is at most its terminal increment plus s by supermodularity, and the displayed bound plus s is $`q-a+q\eta x\lt T`$. Thus there is no positive score at step two. This eliminates the final possible failure.

### One or two exceptions

We may prescribe y as second position if all exceptions then lie in the first two slots, the second increment is at most $`C-a`$ and y is exceptional. Indeed, among the other positions at most one has increment above T over the first position z, because the total omitting y is below $`2T`$. Use scores from step three with initial index one. If a failure uses prefix one at position j, its increment over z is below $`E\le T+2b`$, so $`j\ge q-1`$. Thus a failure yields a run of length at least two even when the second step is skipped. On a run starting at step three the estimate (4) of the sparse argument loses at most a, since at most one chosen position can have positive score from prefix one. All later runs have the full bound. This loss requires $`j\ge q-1`$ since the increment over prefix one is below E. Thus the run length in case of a loss is at least $`q-3\ge3`$. Hence (2) rules out failure.

If there is only one exception y, some z has $`W(y\mid z)\le C-a`$. Otherwise every other position would have increment over y exceeding $`C-a-W(y)\ge C-a-T\ge T`$. The resulting total would exceed $`qT\ge Z`$. This permits the prescribed choice. With two exceptions y,w we can prescribe one after the other unless both directions exceed the step two cap.

In that last case put $`M=\max(W(y),W(w))`$. The residual after y,w is less than $`E-M`$. Choose z minimizing the increment over the pair among the other $`q-1`$ positions, then t minimizing the increment over y,w,z among the remaining positions. Use z,t first and y,w last. Over z the increments of y and w are at most
```math
 M+(E-M)/(q-1)\le T
```
by (1) since $`M\le s`$. The sum of these two successive minimum increments is at most $`2(E-M)/(q-1)`$ by increasing minima. The increments of y and w over z,t are thus at most
```math
 M+2(E-M)/(q-1)\le T+2(a+G)/(q-1)\le T+a.
```
Over z at most one of the other middle positions can have increment above T since the total omitting y is below $`2T`$. Fill the remaining middle positions with one of low increment in position $`q-1`$. For this order all required increments on intervals of positive rate are at most E because an exception is omitted. The only caps possibly below E are the final pair's over prefixes through length two and position $`q-1`$ over prefixes through length one, just checked.

### At least three exceptions

Choose a first pair leaving at least three exceptions. Over the pair at most one position can have increment above T, as two would cost more than $`2T`$ while missing an exception. Put two of the remaining low exceptions last and choose a further low position at $`q-1`$. The same bounds by E prove all the requirements, completing the second tree.
