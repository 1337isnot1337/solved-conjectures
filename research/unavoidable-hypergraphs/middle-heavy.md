# The case of a heavy four-set

We finish the triple case of the [intermediate construction](middle.md). Retain its notation. Here $`11\le q\le14`$, $`N=q-2`$, $`1/q\le T\le1/(q-1)`$ and $`U=1/N`$. All pair weights are at most $`1/2`$. We have a four-set Q of weight above $`1/3+2T`$ with a pair A of weight above T, from the first addition in the growth process. The new triple Z can be ordered arbitrarily.

## When the pair can be completed

First suppose some Z containing A has every outside increment over Z at most $`1/3`$. Reserve $`Q\setminus Z`$ for B and write
```math
 k=|Q\setminus Z|\in\{1,2\},\qquad S=Q\cup Z,\qquad
 L=1-w(S)\lt 2/3-2T .
```
On the $`N-k`$ remaining points put $`v(F)=w(S\cup F)-w(S)`$. Let $`E=\{y:v(y)\le T\}`$ have size M. Since the sum of singleton increments is at most L,
```math
 M>N-k-(2/3-2T)/T\ge q/3-k.
```
The nondecreasing supermodular residual function
```math
 v(F)-T|F\setminus E|
```
has total
```math
 L'=L-(N-k-M)T\lt(k+M)T-1/3 .
```

**At most four candidates.** If $`M=2`$ then $`q=11`$, $`k=2`$. At least three points have $`v(y)\le U`$ since $`7-(2/3-2/11)\cdot9>2`$. Use the two points in E for the last pair and one of these extra points for the first point of Y. We have $`L'\lt4/10-1/3`$, so every v increment is at most $`T+L'\lt P`$. Complete B arbitrarily outside Y. The increment bound also gives the two terminal inequalities in condition 4.

For $`3\le M\le4`$,
```math
 L'\lt6/(q-1)-1/3\le P,\qquad L'\le1/3 .
```
The first comparison is tightest at $`q=11`$, giving $`4/15\le5/18`$. Take any three members of E as Y. Include in B all points outside S with $`v(x)>P`$. There is at most one such point since each costs more than $`1/6`$ in the residual function and $`L'\le 1/3`$. Complete B outside Y. All v increments are at most $`T+L'\le D`$ and those on E are at most $`L'\le\min\{P,1/3\}`$. This proves all required bounds, since conditioning on Z or z only gives smaller increments than conditioning on S.

**At least five candidates.** Complete B with a set F of $`b-k`$ points outside S, including every point with $`v(x)>P`$. There is room. For $`q=11,12,13`$ one has $`L\lt 2/3-2/q\le 2P`$ and $`b-k\ge1`$. For $`q=14`$ one has $`L\lt 3P`$ and $`b-k\ge2`$.

Arrange that all increments over F in v are at most $`1/3`$. If the required points fill F this follows since $`L-P\lt1/3`$. Otherwise fill all but the last place preferring points outside E and then apply the [one-position fact](interval-select.md) since $`L\lt2/3`$. At most one member of E is used unless all points outside E have been taken.

Let C be the members y of $`E\setminus F`$ with $`v(y\mid F)\le P`$. At most one fails except possibly at $`q=14`$ when two may fail. For two failures we must have $`L'>2P`$ since both are in E. This implies $`M\ge7`$ by the bound on $`L'`$ above. Thus $`|C|\ge3`$, also when all points outside E are in F since $`N-b\ge6`$. With exactly three candidates there is at least one failure, so the weight left after fixing their complement is at most $`L-P\lt1/3`$. Keep the three. Otherwise choose four candidates, fix their complement and leave three by the one-position fact at threshold $`1/3`$, since at most L remains. In both cases apply that fact once more on Y at threshold $`1/2`$ to choose its first point. Every member of Y is in E, so condition 3 holds throughout. This proves conditions 1 through 4.

## When the pair cannot be completed

By the [one-position fact](interval-select.md) conditioned on A, there is a set J containing A with at most six points and
```math
 w(J)>2/3+w(A)>2/3+T.
```
Take one point in J and complete it to Z by the two-position fact at threshold $`1/3`$ on all remaining points, or just those in J if $`|J|=6`$. In the latter case the points outside J have increments over Z below $`1/3`$ automatically. Thus condition 1 holds and $`|J\setminus Z|\le4`$.

Among the points outside $`J\cup Z`$ there are strictly more than
```math
 N-4-(1/3-T)/T\ge 2q/3-5\ge2
```
with increment at most T over Z, by summing their increments over $`J\cup Z`$. Reserve three such candidates for Y, or four if $`q=14`$.

We can choose B disjoint from the reserved points and meeting condition 2. Include every x with $`w(x\mid Z)>P`$. There are at most three since $`P\ge1/4`$. If these fill B then the remaining weight is below $`1/3`$. With at least two required points but room left, fill all but one place then use the one-position fact with threshold $`1/3`$, since less than $`1/2`$ remains. With at most one required point fill all but two places and use the two-position fact with threshold $`1/3`$. In this last step there are at least five points to choose from even omitting the reserved ones, since $`N-b\ge6`$ and four are reserved only at $`N=12`$.

Finally, all increments on the reserved points are bounded above by $`1-w(J)\lt 1/3-T`$, since the points are outside J. This gives the terminal bounds and also the bound P over $`Z\cup B`$ for $`q\le13`$, since $`1/3-1/q\le1/6+1/(q-2)`$ there. For $`q=14`$, at most one of the four can fail the P bound over $`Z\cup B`$, by summing increments over $`Z\cup B\cup J`$. Keep three that pass. This gives the remaining conditions and completes the construction.
