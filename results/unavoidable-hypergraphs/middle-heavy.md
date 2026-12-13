# The case of a heavy four-set

We finish the triple case of the [intermediate construction](middle.md). Retain its notation. Here $`10\le q\le14`$, $`N=q-2`$, $`1/q\le T\le1/(q-1)`$ and $`U=1/N`$. All pair weights are at most $`1/2`$. We have a four-set Q of weight above $`1/3+2T`$ with a pair A of weight above T, from the first addition in the growth process. The new triple Z can be ordered arbitrarily.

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

**At most four candidates.** If $`M=2`$ then $`q=10,11`$ and $`k=2`$. At least three points have $`v(y)\le U`$ since
```math
 N-2-(2/3-2/q)/U>2 .
```
Use the two points in E for the last pair and one of these extra points for the first point of Y. We have $`L'\lt4T-1/3`$, so every v increment is at most $`T+L'\lt P`$. Complete B arbitrarily outside Y. The increment bound also gives the two terminal inequalities in condition 4.

For $`3\le M\le4`$ we have $`L'\lt6/(q-1)-1/3\le1/3`$. Include in B all points outside S with $`v(x)>P`$. There is at most one since each costs more than $`1/6`$ in the residual function. Complete B outside E. All v increments are at most $`T+L'\le D`$ and those on E are at most $`L'\le1/3`$. At most one point of E can have increment above P given $`Z\cup B`$ since each failure costs above P in the residual function. For $`M=3`$ there are none since $`L'\lt5/(q-1)-1/3\le P`$. Use any three passing points in E for Y. This proves the required bounds, since conditioning on Z or z gives no larger increments than conditioning on S.

**At least five candidates.** Complete B with a set F of $`b-k`$ points outside S, including every point with $`v(x)>P`$. There is room. For $`q=10,11,12,13`$ one has $`L\lt 2/3-2/q\le 2P`$ and $`b-k\ge1`$. For $`q=14`$ one has $`L\lt 3P`$ and $`b-k\ge2`$.

Arrange that all increments over F in v are at most $`1/3`$. If the required points fill F this follows since $`L-P\lt1/3`$. Otherwise fill all but the last place preferring points outside E and then apply the [one-position fact](interval-select.md) since $`L\lt2/3`$. At most one member of E is used unless all points outside E have been taken.

Let C be the members y of $`E\setminus F`$ with $`v(y\mid F)\le P`$. At most one fails except possibly at $`q=14`$ when two may fail. For two failures we must have $`L'>2P`$ since both are in E. This implies $`M\ge7`$ by the bound on $`L'`$ above. Thus $`|C|\ge3`$, also when all points outside E are in F since $`N-b\ge5`$. With exactly three candidates there is at least one failure, so the weight left after fixing their complement is at most $`L-P\lt1/3`$. Keep the three. Otherwise choose four candidates, fix their complement and leave three by the one-position fact at threshold $`1/3`$, since at most L remains. In both cases apply that fact once more on Y at threshold $`1/2`$ to choose its first point. Every member of Y is in E, so condition 3 holds throughout. This proves conditions 1 through 4.

## When the pair cannot be completed

By the [one-position fact](interval-select.md) conditioned on A, there is a set J containing A with at most six points and
```math
 w(J)>2/3+w(A)>2/3+T.
```
Choose a triple Z with all outside increments at most $`1/3`$, leaving at most three points of J outside Z.

* For $`|J|\le4`$ take any point in J. Complete it by the two-position fact at threshold $`1/3`$ on the rest.
* For $`|J|=6`$ do the same but choose the two further points within J by applying the fact on the five points left in J.
* For $`|J|=5`$ take one point outside J and use that fact within J after fixing this point.

In the last two cases all outside increments at points not in J are below $`1/3`$ since even the increment given all other points is at most $`1-w(J)`$. This proves condition 1.

Among the points outside $`J\cup Z`$ there are strictly more than
```math
 N-3-(1/3-T)/T\ge 2q/3-4>2
```
with increment at most T over Z, by summing their increments over $`J\cup Z`$. Reserve three such candidates for Y, or four if $`q=14`$. Choose B containing $`J\setminus Z`$ and avoiding the reserved points. Every increment on any point outside $`Z\cup B`$ is at most $`1-w(J)\lt1/3-T`$, even given its entire complement.

This gives condition 2 and the terminal bounds, since $`P\ge1/3-T`$ for $`q\le13`$. For $`q=14`$ we need the bound P also on X. If a point outside $`J\cup Z`$ has increment above P given Z, include it in B. This is possible since $`b=4`$ and at most one point can have this property. Such a point is not reserved. Among the four reserved points at most one can have increment above P given $`Z\cup B`$, by summing increments over this set. Keep three that pass. This gives the remaining conditions and completes the construction.
