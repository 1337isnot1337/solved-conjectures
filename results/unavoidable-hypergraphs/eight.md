# Eight positions after the initial block

We extend the [block lemma](middle-tail.md) to $`N=8`$. In its notation
```math
 b=3,\qquad U=1/8,\quad P=7/24,\quad D=11/24 .
```
We retain its hypotheses with these additional conditions.

* If $`M=3`$, either $`t\le1/9`$ or all three members of E have increments at most U given $`V\setminus E`$.
* If there is a distinguished candidate a, then $`w(a)\ge1/10`$.

As before write $`R(A)=w(A)-t|A\setminus E|`$, $`L=R(V)\le Mt`$ and $`G=V\setminus E`$. Mandatory points have weight above P and cost above $`1/6`$ in R. The conclusions of the block lemma are unchanged.

## Three candidates

Take $`Y=E`$. There are at most two mandatory points, and $`L\le3/8`$ takes care of the last pair. When all three increments over G are at most U, first fix two points of G including all mandatory ones. Use the [one-position fact](interval-select.md) at threshold $`1/3`$ in R on the three other points of G to complete B. This gives the D bound on G outside B, and the assumed U bound suffices throughout Y.

Otherwise $`L\le1/3`$. The D and terminal bounds follow immediately. If there is a mandatory point, include it and fill B from G. An increment above P in Y over B would exceed the remaining weight in R. If there is none, try three triples in G with empty common intersection, possible on five points. If every trial fails, the failing point y must be the same for every trial. Two different failures would cost more than $`2P`$ by adding both points after all of G. The three triples enlarged by y each have residual weight above P. Applying supermodularity twice to their intersection gives
```math
 R(y)>3P-2L\ge5/24>U,
```
which is impossible.

## Four or five candidates

Take two points of G including as many mandatory ones as possible and call them F. There are at most three mandatory points since $`L\le5/8`$. If there are three, take them all for B, leaving residual weight below $`1/8`$, and keep any three candidates.

Otherwise use the one-position fact after F in R at threshold $`1/3`$, valid since $`L\le5/8`$. If some point outside E can be used for the last place of B, take it. We have the D bound on the remaining points. As in the block lemma let C consist of the candidates y passing $`w(y\mid B)\le P`$. Each failure costs more than P in R. Thus at most one fails for $`M=4`$ and at most two for $`M=5`$. If $`|C|=3`$ and at least one failed, the weight after fixing the complement is below $`5/8-P=1/3`$. If $`|C|=4`$, it is at most $`1/2`$ for $`M=4`$ and below $`1/3`$ for $`M=5`$. If $`|C|=5`$ it is at most $`5/8`$. The [terminal selection](middle-tail.md) applies in every case.

Suppose the last place must come from E. When $`M=4`$ the two points in $`G\setminus F`$ have outgoing arcs at threshold $`1/3`$ in R after F. As in the proof of (1) of the block lemma one can take a last point v in E with $`R(G+v)>1/3`$. Keep the other three candidates. Every residual increment on them is at most $`1/2-1/3`$ since even after fixing all other points it cannot exceed the residual weight left after $`G+v`$.

For $`M=5`$ there is just one point of $`G\setminus F`$. By assumption it fails, so some y in E has $`R(G+y)>1/3`$. Choose any valid last point v by the one-position fact. Keep three members of E other than y and v. Their increments are below $`5/8-1/3=P`$ even given their full complements. This proves the assertion also if y and v coincide.

## Six or more candidates

First suppose $`M=6`$. Include both points of G in B. The weight left is at most $`6/8`$. Use the one-position fact at threshold D on E to complete B. The five remaining points are in E. At most two fail the test at P over B since $`6/8\lt3P`$. The weight remaining after excluding the failures is at most $`6/8-jP`$ when j points fail. This is below $`5/6,1/2,1/3`$ respectively for $`j=0,1,2`$. Apply terminal selection.

If $`M=7`$, include G in B and choose two more at threshold P using the two-position fact, since at most $`7/8=3P`$ remains. If a distinguished point is among the remaining five then the total remaining may exceed $`5/6`$. In this case instead include both G and the distinguished point in B and complete B using the one-position fact at threshold D. The weight after G and the distinguished point is at most $`4/5`$, since $`t\ge w(a)\ge1/10`$. Thus at most two of the five remaining points fail the P test.

When $`M=8`$ without a distinguished point, use the three-position fact below to choose B at threshold P. All five remaining points qualify.

Finally suppose $`M=8`$ with distinguished a. Put a into B, leaving seven points of total weight at most $`9/10`$. In this paragraph use the conditional weight on these seven points. We can select a pair to complete B so every outside increment is at most D and at most two exceed P. To see this, any given point can be completed to a pair meeting the D bound by the one-position fact since $`2D\ge9/10`$. If any singleton has weight at least $`9/10-3P=1/40`$, choose that point. Otherwise take any pair meeting the D bound. If three outside increments exceed P, those three with the chosen pair form a five-set of weight above $`3P`$. Use its complementary pair instead. The increment of any point of the five-set given this new pair is below $`2/40`$. Indeed its singleton weight is below $`1/40`$, and adjoining the complementary pair to that singleton costs less than $`1/40`$ since adjoining it to the full five-set does.

In all cases with $`M\ge7`$ we have five undistinguished points left after B and at most two failures. With no failures leave three using the two-position fact at threshold $`1/3`$. With one failure the remaining weight is at most $`9/10-P\le2/3`$, so use the one-position fact. With two failures the remaining weight is at most $`9/10-2P\le1/3`$. Use the one-position fact at threshold $`1/2`$ within the selected three to choose the first point. This proves the block lemma for eight positions.

## Three-position fact

On at least seven points, for total at most $`4c`$, there is a triple B such that all remaining increments over B are at most c. We give the proof for completeness.

Call U safe if all its points have increments at most c given its complement. Unions of safe sets are safe. Every four-set contains a nonempty safe set, by discarding points that fail the test until all those left pass. Four discards would cost above $`4c`$. As in the two-position fact, choose a maximal I containing no nonempty safe set. Then $`|I|\le3`$, and each x outside I belongs to a safe set $`B_x+x`$ with $`B_x\subseteq I`$. Form U by uniting these sets for all but four points x outside I. For the four omitted points consider the sets $`A_x=I\setminus(U\cup B_x)`$.

In any family of more than m subsets of an m-set some nonempty subfamily indexed by J has intersection of size $`|J|-1`$. Indeed take an empty member if possible. Otherwise let $`d_y`$ count members containing y. Some incidence $`y\in A_i`$ has $`d_y>|A_i|`$. If not, summing $`1/d_y`$ over incidences gives at least the number of members but at most m. Restrict $`|A_i|`$ other members containing y to $`A_i-y`$. Apply induction on m and then append i. The intersection gains exactly y, as required. This includes repeated members.

Use this on the four sets and adjoin to U the safe sets for the selected J. The safe union misses $`4-|J|`$ points outside I and $`|J|-1`$ inside. Its three missing points give B.
