# Choosing the rows when the gap grows

We prove (5) of [the estimate in the window](band.md), apart from its stated link case. Use the notation there, in particular $`F>12\Delta`$. For a position y its terminal increment is $`F-w_i(V\setminus\{y\})`$, where V is the full set in that input.

## Marked sets

Put $`B=F/2-\Delta`$. Use $`N_i(b)=M_i(b)`$ except at two positions in an R, where
```math
 N_i(2)=X_i=\min(x_i,F/2).
```
Whenever $`x_i>F/2`$, we will choose an endpoint of a maximizing pair as row. Its terminal increment is at least $`x_i`$ since the other endpoint has singleton weight zero. Thus the column pairs will indeed have weight at most $`X_i`$. At most one R requires this choice by (3) and the alternatives to it in the window estimate.

For each R and $`2\le b\le q-1`$, mark a set T of $`b+1`$ positions in i when
```math
 w_i(T)+\sum_{\ell\ne i}N_\ell(b)\ge bC+q .
 \tag{1}
```
Only marks containing the row can cause failure. A mark of weight m costs $`m-M_i(b)`$, which is at least $`D_b+q`$. Adjoining the mark to any set missing one or more of its positions gains at least this cost, by supermodularity.

* Marks on four positions cost at least B. Marks on five or more cost at least $`2F/3-\Delta>F/2+\Delta`$, by (4) in the window estimate.
* On triples, $`v+\sum_R X_i\le C+F/2`$ by the pair alternatives. Thus $`m\ge B+X_i`$, giving cost at least B unless $`x_i>F/2`$. In this exception $`m\ge F-\Delta`$, so there is no larger mark in i. Moreover (3) of the window estimate is impossible, since under (3) the mark would require $`m\ge F-\Delta-e+x_i`$ and $`x_i\le C-u`$. In fact $`e\le u\le C-x_i`$ gives $`F-\Delta-e+x_i\ge q+2x_i>F`$.
* For each $`b\ge3`$ at most one R has any mark of size $`b+1`$. Adding (1) for two such systems, and using monotonicity in all others, would give
```math
 \sum_i M_i(b+1)\ge bC+D_b+2q>(b+1)C-D_{b+1}
```
  by (4) and $`C>5F/6`$. Also at most one R can have a **full** marked triple, meaning one of weight F. Indeed outside a full set all increments vanish. Thus a maximizing pair can be taken inside that triple and its extension satisfies (2) in the window estimate.

A mark on five or more positions is the sole mark in its system. Indeed it precludes $`x_i>F/2`$, and two gains, one at least B and the other strictly above $`F/2+\Delta`$, are impossible in either order. For the smaller marks in a system with $`x_i\le F/2`$ we record two facts.

1. Two distinct marks of the same size each weigh at most $`F-B=F/2+\Delta`$, and the maximum on one fewer position is at most $`2\Delta`$. The union of any two contains all marks of that size, since $`3B>F`$.
2. If a marked triple and a marked four-set coexist, the four-set weighs at least $`2B`$. It is the only marked four-set and contains all marked triples. Each such triple weighs at most $`F-B`$.

Both facts follow by adjoining marks, taking the smaller first when their sizes differ. We handle triples in a system with $`x_i>F/2`$ separately below.

## Two positive terminal increments

Choose two R systems with no mark at any $`b\ge a+3`$. There are enough, since only $`q-a-3`$ such sizes occur and there are $`q-a-1`$ systems. Include any system with $`x_i>F/2`$. In each unchosen R take the row outside all marks, possible since their union is either a single proper mark or has size at most eight.

In each chosen R with $`x_i\le F/2`$ let U be the union of all marks, empty if none. It has size at most $`\max(8,a+3)`$. If $`w_i(U)\lt F`$ take a row outside U of positive terminal increment, which exists by adjoining the complement. Otherwise choose a row in U. Every such row has terminal increment at least B by the cost of a mark containing it. For $`x_i>F/2`$ retain the endpoint rule.

These two positive terminal increments suffice at b equal to q, because $`qC+q=kF`$. Call a system active if it has a mark through the chosen row. There are at most two active R systems. At every $`b\ge\max(8,a+3)`$ in an active R the maximum on b columns falls short of $`M_i(b)`$ by at least B. Indeed its full U fits in b positions, while omitting the row loses B. For $`x_i>F/2`$ an active mark weighs at least $`F-\Delta`$ by the triple bound or the four-set cost, and the column maximum is at most $`F-x_i`$, giving the same conclusion.

## The row of A

In (1) now mark sets in A for $`1\le b\le q-1`$, using the **actual** maxima on b columns in the other systems, whose rows have been chosen. By $`D_b\ge C-u`$ every such mark weighs at least $`F-\Delta`$. Its cost is at least q, and at least B for $`b\ge2`$ by the same estimates as above, using $`v+\sum_R X_i\le C+F/2`$ for pairs of columns.

Consequently a mark of size at least three is the only mark in A. If there are only pair marks, they meet pairwise since each weighs more than half the total. Their union has size at most $`2+\Delta/q`$ by starting with one and charging at least q for every additional position. Outside this union there is a singleton of weight less than q, since otherwise the singleton weights outside would sum to more than $`\Delta`$. With no marks a minimum singleton weighs at most $`F/(q+1)\lt q`$. Whenever possible choose a row of weight less than q outside all marks and put a heaviest singleton in column one, arranging the other A columns arbitrarily. This settles A, including zero columns.

We also describe the one-column condition in the R systems. For any choice of A row of weight less than q, the heaviest singleton is a column. Every other A singleton weighs at most $`v-u`$ and $`v+\sum_R x_i\le C+u`$ by $`D_2\ge C-u`$. Thus we need only choose the mate z of the row y at column one so that
```math
 w_i(yz)\lt F-\Delta-u=C+q-u .
 \tag{2}
```
If this restricts any choice then (3) in the window estimate is impossible. We have $`v=u`$, $`e=0`$, and this is the sole R with a positive pair maximum.

### When the A row must lie in its mark

There remains the possibility of a sole A mark T of size $`b+1\ge3`$ with all outside singleton weights at least q. There are at most $`\lfloor\Delta/q\rfloor=a-1`$ such positions. Hence $`b\ge q-a+1\ge\max(12,a+3)`$. By (4) of the window estimate
```math
 u\le M_A(b)\le F-q-D_b\le\Delta+F/6 .
```
No R is active, since the loss of B in the b-column maximum would require A weight at least $`F-\Delta+B>F`$. Also (2) is free. Otherwise $`x_i\ge F-\Delta-u>2F/3`$ would give loss at least $`2x_i-F>\Delta`$ by the endpoint rule, again impossible.

Choose a minimum singleton in A as row and fix all other orders except A. Place the b nonrow positions of T on columns minimizing the sum of the other weights. In any fixed input the average b-set weight over any collection of at least $`b+1`$ available columns is at most $`b/(b+1)`$ times the maximum weight on $`b+1`$ columns. This follows by exposing a uniform random order, since expected successive increments are nondecreasing by supermodularity and exchangeability. Thus with $`m=w_A(T)`$ the total is at most
```math
 m+\frac b{b+1}((b+1)C-D_{b+1}-m)\lt bC+q ,
```
since $`m\le F\lt (b+1)q+bD_{b+1}`$ by (4). Move the heaviest singleton to column one by a common relabeling if necessary. This finishes this case.

In the ordinary case we still have to [arrange the R columns](band-columns.md).
