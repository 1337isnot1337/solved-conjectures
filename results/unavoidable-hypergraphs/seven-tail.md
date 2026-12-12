# Seven positions and a shorter middle block

Here are two selection lemmas used in the [nine- and ten-uniform construction](seven.md). Throughout put
```math
 U=1/7,\qquad A=5/14,\qquad P=13/42,\qquad
 D=19/42,\qquad J=2/7 .
```
Weights are nondecreasing and supermodular, with empty weight zero.

## Strengthening the initial pair

On nine points with total weight at most one, we can choose a pair Z such that
* all outside increments over Z are at most A, with at most two above P, and
* at least three are at most U. If exactly three, those three have increments at most U over their entire complement.

Indeed take a pair from the [starting pair argument](middle.md). If three outside increments exceed P, let Q consist of that pair and those three points. Its weight is above $`3P=13/14`$, while the original pair has weight below $`1/14`$. Take two points outside Q as a trial pair. Both other points outside Q and both original points have increments over the trial pair below U. This holds because adding the trial pair to any subset of Q costs less than $`1/14`$.

If this trial leaves all increments at most P we are done. Otherwise some y in Q has increment over it above P. Then $`w(y)>P-1/14>1/14`$ and $`w(Q)-w(y)\lt1-P\lt2A`$, by adjoining y to the trial pair and then adding the rest of Q. Use the [one-position fact](interval-select.md) inside Q after fixing y to complete it to a pair with all increments at most A. Outside Q all four increments are below $`1/14`$. This new pair costs more than $`1/14`$ and so cannot leave three increments above P.

## Selecting the two middle positions

Now work on a set V of seven points with total at most one. Suppose $`1/9\le t\le1/7`$, $`w(V)\le7t`$, and $`E=\{y:w(y)\le t\}`$ has size $`M\ge3`$. Assume there are at most two mandatory points, those of weight above P. We may distinguish a single point a of E if $`w(a)\ge1/9`$. If $`M=3`$ we assume in addition that either
* all three increments over $`G=V\setminus E`$ are at most U, or
* $`t\le1/8`$ and all three increments over G are at most $`1/3`$.

There are a pair B containing the mandatory points and a disjoint triple $`Y\subseteq E`$ such that
```math
 \begin{aligned}
 w(x\mid B)&\le D && (x\notin B),
 \\ w(y\mid B)&\le J,\qquad w(y\mid V\setminus Y)\le1/3 &&(y\in Y).
 \end{aligned}
```
Moreover we may choose the first point of Y, taking a if present, so the last two points have increments at most $`1/2`$ over their complement.

As in the [larger block lemma](middle-tail.md), the residual weight $`R(S)=w(S)-t|S\setminus E|`$ is nondecreasing and supermodular with total $`L\le Mt\le M/7`$. Each mandatory point costs above $`P-t\ge1/6`$ in R.

### Terminal choices

Suppose C is a set of candidates in $`E\setminus B`$ passing the J bound, and write $`L_C=w(V)-w(V\setminus C)`$. It suffices to have
```math
 \begin{array}{c|ccc}
 |C|&3&4&5
 \\ L_C\ \text{at most}&1/3&4/7&6/7 .
 \end{array}
```
For three this is immediate. For four apply the one-position fact at threshold $`1/3`$ to leave three. For five without a distinguished member use the two-position fact. Whenever we may choose the first point of Y freely, use the one-position fact at threshold $`1/2`$. If the distinguished point is used from four, the last two have remaining weight at most $`4/7-1/9\lt1/2`$.

For five with a distinguished member, condition on the complement. The [distinguished candidate proof](middle-tail.md) works for total at most one provided the total minus the singleton at a is at most $`5/6`$, as here since $`6/7-1/9\lt5/6`$. To detail the adjustment, in that proof the large increment at p gives $`w(C-p)-w(a)\lt1/3`$. This suffices to force $`w(p\mid a,x)>1/3`$ for every other x, and after a and p are fixed with x the remaining weight is below $`1/2`$. All three-increment contradictions use only the total at most one. At the end the increment at i given j and k is at most $`1/3`$ by conditioning also on a. The increment at a given j and k is at most $`1/3`$ since p and then i each cost above $`1/3`$ after that. Once a is fixed the final pair argument uses only the total minus its singleton. This proves the stated sufficiency.

### Three candidates

Take $`Y=E`$. The initial assumptions give the terminal bounds, using $`L\le3/7`$ for the last pair. If a mandatory point exists include all mandatory points in B and fill from G. The residual weight after B is less than $`3/7-1/6\lt J`$, which suffices since $`t+J\lt D`$.

Otherwise some pair B in G satisfies the D bound within G. Indeed fix one point and use the one-position fact for R on the other three at threshold $`D-t`$ since $`L\le3/7\lt2(D-t)`$. If every member of E meets the J bound over G, this suffices. In the remaining case $`t\le1/8`$ and some increment on E over G costs more than J in R. Then $`R(G)\lt3/8-J`$, so **any** pair from G meets the D bound within G. Try two disjoint pairs. Failures at J for different members of E cost more than $`2J`$ in R. Failures for the same y cost more than $`2J-R(y)\ge2J-1/8>3/8`$ by supermodularity. Thus a pair works.

### Four candidates

If both places are mandatory, take them. The remaining residual weight is below $`4/7-1/3\lt J`$. Otherwise choose a point in G including the possible mandatory point. Choose the second point using the one-position fact for R at threshold J, possible since $`L\le2J`$. The D bound follows from $`t+J\lt D`$. If possible use a second member of G, leaving all four candidates.

If forced to use a point v of E, choose it so $`R(G+v)>J`$. Indeed the two other points of G both have outgoing arcs at threshold J after the first point. An arc between them gives the bound immediately. Otherwise an arc to a member v of E gives the bound and v is a sink. A reverse arc would contradict the outgoing arc of the other point of G since two disjoint arcs or a path of length two on distinct points would cost above $`2J`$. Use the remaining three candidates since $`L_{E-v}\lt J`$.

### Five candidates

If both points of G are mandatory take them. The remaining residual weight is below $`5/7-1/3`$, so the D bound holds on E, and at most one fails at J. With a single mandatory point fix it. The remaining residual weight is below $`5/7-1/6\lt2J`$. Use the one-position fact in R at threshold J to complete B. There are four or five candidates and the bounds in the terminal table hold in both cases.

With no mandatory points try $`B=G`$. If all increments on E meet the D bound, there are at most two failures at J. With j failures one has $`L_C\le5/7-jJ`$, which suffices. Otherwise some $`x\in E`$ has $`w(x\mid G)>D`$. Each of the other four candidates has even its full increment below $`5/7-D\lt J`$ by considering R after $`G+x`$.

Take one of these four for the first place of B and the other three for Y. To complete B choose a point in $`G+x`$ leaving both other increments within D. Indeed draw the arcs of failure at D there after the first point. No member of G can start an arc to the other. After such an arc, adjoining x would cost another increment above D, impossible since $`t+2D>1`$. If both instead have arcs to x then x has no outgoing arc, by the same bound on a path starting in G. Thus a sink exists. The three points of Y meet even the full increment bounds.

### Six candidates

Use the one point of G in B. At most $`6/7\lt2D`$ remains. Apply the one-position fact at D to complete B. There are at most two failures at J since $`3J=6/7`$. With j failures $`L_C\le6/7-jJ`$, giving the required bounds.

### Seven candidates

If no point is distinguished, take a trial pair by the two-position fact at D. Five points remain, and call an increment over the pair above J a failure.

* With no failure use the two-position fact at $`1/3`$ to leave three. With at least three failures the pair together with three failures forms a five-set of weight above $`3J=6/7`$. Use its complementary pair instead. Every increment over this new pair is below $`1/7+U=J`$ since adding the pair to any singleton in the five-set costs less than $`1/7`$.
* With exactly two failures keep the three passing points if their increments over their complement are at most $`1/3`$. Otherwise the pair, the failures and a point violating this last bound form a five-set of weight above $`2J+1/3>6/7`$. Again use its complementary pair.
* With one failure, let F consist of the trial pair and the failing point. Among the remaining four, if one point can be fixed so the three others have increments at most $`1/3`$ over F and that point, we are done. Otherwise each has an outgoing arc at threshold $`1/3`$ given F. By the one-position fact $`w(F)\lt1/3`$. We now have exactly the hypotheses of the [terminal check](seven.md). This gives the required pair B and triple Y, possibly changing the trial pair.

In every successful choice above take the first point of Y by the one-position fact at $`1/2`$.

With a distinguished point put it first into B, leaving six points of total at most $`8/9`$. In this paragraph the weights are conditional on that first point. Choose a second point with all increments at most D by the one-position fact. We can do so with at most two increments above J. Otherwise the point and three neighbours with increments above J form a four-set Q of weight above $`3J`$. Each singleton in this six-point problem has weight at most $`8/9-2J`$, since after any one point two of those three neighbours can still be added at cost above J each. Choose a point outside Q. All increments given it are at most
```math
 8/9-2J+(8/9-3J)\lt D
```
by comparison with adding it to the full Q. If still three exceed J, those three have singleton weights above $`J-(8/9-3J)`$. Choose one of those three. Every other increment is at most D, since otherwise adjoining that other point, then another of the three, would give total above $`2(J-(8/9-3J))+D>8/9`$. Three increments above J are now impossible by the weight of the chosen point.

Thus we have five undistinguished candidates before testing at J. If j fail, the remaining weight is at most $`8/9-jJ`$. For $`j=2`$ this is below $`1/3`$, for $`j=1`$ below $`2/3`$. Use the three points themselves, the one-position fact on four or the two-position fact on five for zero failures, and choose the first of the three by the one-position fact at threshold $`1/2`$.
