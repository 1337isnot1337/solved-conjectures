# Row choices with two fewer inputs

We prove (4) of [the critical estimate](two.md), except in the stated link case. Use the notation and inequalities there.

## Possible obstructions

For sets of b positions put $`N_i(b)=M_i(b)`$ except in the R systems at b equal to two, where we use
```math
 N_i(2)=X_i=\min(x_i,F/2).
```
We will arrange for all column pairs to have weight at most $`X_i`$ by our choice of row y. Indeed whenever $`x_i>F/2`$ choose y maximizing the terminal increment $`F-w_i(V\setminus\{y\})`$, with V all positions of this system. It is at least $`x_i`$ by either end of a maximizing pair, since singletons have weight zero. The complement of y then weighs less than $`F/2`$.

For $`1\le b\le q-1`$ in A and $`2\le b\le q-1`$ in an R, mark T of size $`b+1`$ if
```math
 w_i(T)+\sum_{\ell\ne i}N_\ell(b)\ge bC+q.
 \tag{1}
```
Only a mark through the row can cause failure at these sizes. Its cost, defined as $`w_i(T)-M_i(b)`$, is at least $`D_b+q`$. Adjoining T to any set missing at least one of its positions gains at least the cost by supermodularity.

In A every mark weighs at least $`u+C-u+q=F-1`$. Two are impossible, since adjoining the larger to the smaller would gain at least q. Take a row outside the possible mark. Its singleton weighs at most one if there is a mark, and otherwise we take a minimum singleton of weight at most $`F/(q+1)`$. This handles zero columns. Choose the heaviest position of A as column one and fix the other A columns arbitrarily.

For an R the only one-column condition is to place a mate z in column one with
```math
 w_i(yz)\lt F-1-u.
 \tag{2}
```
Indeed the other A singletons weigh at most $`v-u`$ and $`v+\sum_R x_i\le C+u`$ by the matching estimate. If (2) restricts choices at all, case (1) of the critical estimate is impossible. Thus $`v=u`$ and this is the only R with a positive pair maximum.

## Sizes and numbers of marks in the R systems

Write $`B=F/2-1`$. All marks in the R systems cost at least B, with one possible exception described below. Those of size at least five cost strictly more than $`F/2+1`$. For sizes at least four these statements follow from (3) of the critical estimate.

For triples, the alternatives there imply
```math
 v+\sum_R X_i\le C+F/2 .
```
Consequently a marked triple weighs at least $`B+X_i`$. This proves the cost bound if $`x_i\le F/2`$. For $`x_i>F/2`$ a marked triple weighs at least $`F-1`$, so it is the only mark here. Indeed another triple added to it costs at least q, and a larger mark cannot have cost B or more with maximum triple weight at least $`F-1`$. This is the possible exception to the cost bound B.

For each b at most one R can have any marks of size $`b+1`$. For triples, marks in two would imply
```math
 \sum_i M_i(3)\ge 2(2C+q)-v-\sum_R X_i
 \ge 3C+2q-F/2>3C-D_3 .
```
This follows by adding the two inequalities (1) and using $`M_i(3)\ge N_i(2)`$ in the remaining systems. For $`b\ge3`$, two systems with marks would similarly imply
```math
 \sum_i M_i(b+1)\ge bC+D_b+2q>(b+1)C-D_{b+1},
```
where the strict inequality follows from (3) of the critical estimate.

A mark of size at least five is consequently the only mark in its system, by adding the larger to the smaller and using the cost bounds. For the remaining sizes we use three observations.

1. If there are two marks of the same size, each has weight at most $`F-B=F/2+1`$, and the maximum on one fewer position is at most two. Any two different marks of that size have the same union U. Indeed no third such mark can extend their union, since $`3B>F`$.
2. If a triple and a four-set are both marked in one system, the four-set weighs at least $`2B=F-2`$. It is the only marked four-set and contains every marked triple, since adding another four-set or a triple outside it would gain at least B.
3. If there are multiple marked triples, every two-column failure in this system must use column one. Indeed, the other inputs must supply at least $`2C+q-(F/2+1)=C+F/2-2`$. Under (1) of the critical estimate this implies $`e\ge F/2-2`$, and off column one the available sum is at most $`F-u+C-u\le C+4`$. If all R pairs have zero weight the required sum exceeds F. Otherwise in the remaining alternative $`v=u`$, so $`u\ge C-2`$, and off column one at most $`F-u+F/2`$ is available. Each of the latter bounds is strictly too small.

## Choosing rows

In each R with a mark of size at least five choose the row outside it. This is consistent with the terminal rule since such a mark requires $`x_i\lt F/2`$. In each other R take a row with positive terminal increment, retaining the maximum terminal rule when required. At most $`q-4`$ of the $`q-2`$ systems R have a mark of size at least five. Thus at least two systems have positive terminal increment. This gives (4) of the critical estimate for b equal to q since $`qC+q=(q-1)F`$.

The following choices specify the rows and some column placements more precisely.

* For a sole mark choose a row of positive terminal increment outside it whenever its weight is less than F and the maximum terminal rule does not apply. Such a position exists by adjoining the complement. If we need a row in a sole mark of weight F, take any of positive terminal increment, maximizing if required.
* With multiple marked triples every row has unrestricted choice in (2) by observation 1. If a four-set is also marked, assign a position outside it to column one. Otherwise assign a position outside the union U of the marked triples to column one. Here $`|U|\le6`$. Take the row within the union of the marks, where there is a positive terminal increment. This settles all marked triples in this case by observation 3.
* With a single marked triple inside a marked four-set, take the row in the four-set outside the triple. Its terminal increment is at least B by the four-set mark. Here the maximum pair weight is at most two, since the maximum triple weight is at most $`F-B`$ and a marked triple costs at least B. Again (2) is unrestricted.
* With multiple marked four-sets, the row choice is specified below. In a system without marks any row of positive terminal increment works at this stage.

If (2) restricts a system with a remaining mark through its row, this is a sole mark, and a mate outside it works. Indeed the mark has weight F, unless the maximum terminal rule applies. Under that rule a triple mark weighs at least $`F-1`$ and a four-set mark weighs at least $`x_i+B>F-1`$. Thus every position outside the mark has terminal increment at most one. Use one such mate in column one.

If there is no mark through the chosen row, we can use any mate satisfying (2). If none exists, all q incident pairs weigh at least q. Their sum is at most F by adjoining their other endpoints to the row successively. Thus $`u=C`$ and all those pairs weigh q. Every j-set through the row has weight $`(j-1)q`$ by the same argument in every order. A nonempty j-set omitting the row weighs at most $`(j-1)q`$ by adjoining the row. Hence there are no marks, since these maxima increase by q and the costs would have to be at least B. Each position has positive terminal increment. If any pair weighs less than q take its endpoints as row and mate. Otherwise we have precisely the [exceptional link case](two-links.md).

## Several marked four-sets in one system

Suppose input i has several marked four-sets. Here (2) is free. If $`|U|\lt q+1`$ take a row of positive terminal increment in U. There is a position outside all marks through that row. This conclusion also holds when $`|U|=q+1`$, for then $`q\in\{6,7\}`$ and the complements in U of distinct marked four-sets are disjoint, each of size at least three. There are only two such marks. Take a row in one outside the other, with positive terminal increment by its cost.

We show that a single column can be assigned this outside position to rule out all failures. Recall $`H=\max_\ell M_\ell(3)`$ and let j attain H. A mark has weight at most $`F/2+1`$. Thus
```math
 F/2+1\ge q+D_3\ge F-1-H/2,
```
so $`H\ge F-4`$ and $`j\ne i`$ by observation 1. Moreover any failing triple of columns S would have
```math
 H-w_j(S)\le F/2+1-(q+D_3)\le 2-(F-H)/2 .
```
In particular $`w_j(S)\ge F-4`$. All triples of weight at least $`F-4`$ in j share a position. To see this, start with one and intersect successively with any such triple shrinking the intersection. Each step loses at most four by supermodularity and at most three steps are possible. The final intersection has weight at least $`F-16>0`$.

If this shared position is the row in j, failure is impossible. Otherwise fix its column and put the outside position in i there. The order in j can be fixed already. Indeed, if a marked triple in j through its row remains to be arranged, its cost is at least q. Its row has terminal increment at least q, ruling out any column triple of weight $`F-4`$ or higher regardless of the arrangement. In that case there is nothing to prevent in i.

## Single marks through a row

After these choices, the only possible remaining constraints are a single four-set and a single triple, each in at most one system. If both require arrangement, they are in different systems. Fix all other orders respecting the choices above.

First arrange the four-set of weight m in input i. Put its three nonrow positions on a triple of columns minimizing the sum of the other already fixed weights. If a mate has been specified for column one in i, that mate is outside the mark. Exclude that column from the minimization. On any set of at least four available columns the mean triple weight in a fixed input is at most three quarters of its maximum four-set weight, by nondecreasing mean successive increments in a random order. Count a still unarranged input at its maximum triple weight, overestimating by at most $`F/4`$ compared with three quarters of its maximum four-set weight. Thus the total in (4) is at most
```math
 m+\tfrac34(4C-D_4-m)+F/4\lt3C+q
```
by $`4q+3D_4>2F`$.

Finally, for a remaining triple of weight m place its two nonrow positions on a pair minimizing the sum of the other weights, again excluding column one if a mate was specified there. The same averaging gives
```math
 m+\tfrac23(3C-D_3-m)\lt 2C+q
```
since $`2D_3+3q\ge F+q-2>F`$. Complete each order arbitrarily. This proves all the required inequalities.
