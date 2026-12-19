# Arranging the columns when the gap grows

Continue with [the rows](band-rows.md). The A order is fixed. At most two R systems are active, and our task is to meet (2) there in every R and prevent failures at marks through their rows. We use the same letters for sets of positions and their assigned columns when the correspondence is clear.

## First mates

An inactive system can take any mate satisfying (2). If none works, all q pairs incident with the row weigh at least q. Their sum is at most F by adjoining their other endpoints successively. Thus $`u=C`$ and each pair through the row weighs q. Every nonempty j-set through the row has weight $`(j-1)q`$ by the same argument in every order. A nonempty j-set missing the row has weight at most $`(j-1)q`$ by adjoining the row. Hence $`M_i(j)=(j-1)q`$ and there are no marks, since $`B>q`$. Every position has positive terminal increment. If any pair weighs less than q take its endpoints as row and mate, preserving all the conclusions about the rows. Otherwise this is the [exceptional link case](band-links.md).

Consider an active R with $`x_i>F/2`$. Its marks are either triples of weight at least $`F-\Delta`$ or a single four-set of weight at least $`x_i+B>F-\Delta`$. Each contains the chosen maximizing pair, since adjoining a missing part of that pair costs at least $`x_i`$.

* In the four-set case choose a mate outside it with pair weight below q. Indeed the $`q-3`$ outside positions have increments over the four-set summing to at most $`\Delta\lt(q-3)q`$. By supermodularity this suffices. Leave the other three positions of the mark for the final arrangement.
* In the triple case, as shown in the row proof, $`v=u`$ and all other R pair weights vanish. The existence of the mark implies $`u\ge C-\Delta`$. Every two-column failure must use column one, since off it the other inputs supply at most $`F-u\lt C-\Delta`$. Starting with the maximizing pair, each new triple adds a distinct position of cost at least $`F-\Delta-x_i\ge q`$. Their number is at most
```math
 \frac{F-x_i}{F-\Delta-x_i}\le 1+\Delta/q\lt a+1 .
```
  There are at least $`q-a-1`$ positions outside all triples. One gives pair weight below q with the row, since $`x_i+(q-a-1)q>F`$ and the sum of incident pair weights is at most F. Put it in column one, eliminating all those failures.

For each other active R the union U of its marks has weight F. If (2) restricts the choice of mate, use any position outside U, of terminal increment zero. This will suffice for single marks. We next check when an outside mate or other special placement is needed for several marks.

## Small triples and several four-sets

If a marked triple weighs at most $`F/2+\Delta`$, any failure there requires column one. Indeed the other inputs must supply at least $`C+F/2-2\Delta`$. Under (3) of [the window estimate](band.md) this requires $`e\ge F/2-2\Delta`$. Off column one the sum is at most $`F-u+C-u\le C+4\Delta`$, too small. If all R pair weights vanish, even F is too small. In the last alternative $`v=u`$ with just one positive R pair maximum. Since other column pairs in R have weight at most $`F/2`$, we would need $`u\ge C-2\Delta`$, and off column one at most $`F-u+F/2`$ is available, again too little.

Thus if there are several marked triples, or a triple and a four-set, in any active R still under consideration, put a mate outside U in column one. All the triples are small by the row proof. There may remain a single four-set to arrange.

Now suppose i has several marked four-sets. These are its only marks, their weights are at most $`F/2+\Delta`$ and $`M_i(3)\le2\Delta`$. For a failure on a triple of columns S we have
```math
 \sum_\ell (M_\ell(3)-w_\ell(S))\le
 F/2+\Delta-(q+D_3)\le 2\Delta-(F-H)/2 ,
```
where $`H=\max_\ell M_\ell(3)`$. Thus $`H\ge F-4\Delta`$, and any j attaining H differs from i and satisfies $`w_j(S)\ge F-4\Delta`$.

If (2) restricts system i then $`u\ge F-\Delta-x_i\ge F-3\Delta`$. The loss in A off column one is at least $`2u-F>2\Delta`$. Thus placing a mate outside U in the first column rules out failures here.

Otherwise there is no restriction on the mate in i. If j is another active R then its terminal increment at the row is at least $`B>4\Delta`$, so no such failure is possible. In every other case fix the order in j now if needed. Any two column triples in j with weight at least $`F-4\Delta`$ intersect by supermodularity and $`F>8\Delta`$. If one exists, assign its three columns in i to positions outside U, possible since $`|U|\le8`$. Then no triple of columns of any mark through this row can meet the weight requirement in j. Finish the order in i arbitrarily.

## Single marks

Only a single mark through the row in each of at most two systems remains to be arranged. Their indices b are distinct by the uniqueness at each $`b\ge3`$ and the uniqueness of a full marked triple. Indeed any remaining triple is the sole mark and has weight F. All remaining marks have $`b\le a+2`$. Fix all other orders.

For each remaining mark in turn, in decreasing b, put its b nonrow positions on a b-set of columns minimizing the sum of the already fixed weights in the other systems. If column one was assigned, it is outside the mark. Exclude it from this choice. There are at least $`b+1`$ available columns.

For $`b\ge3`$ count a still pending system by its maximum b-column weight. This is at most $`F-B`$ by the row terminal increment and at most its maximum on $`b+1`$ positions. Its excess over $`b/(b+1)`$ times the latter is therefore at most $`(F-B)/(b+1)`$. By the averaging argument in the row proof the total including the mark of weight m is at most
```math
 m+\frac b{b+1}((b+1)C-D_{b+1}-m)+\frac{F-B}{b+1}\lt bC+q .
```
Indeed $`(b+1)q+bD_{b+1}\ge q+2F-3\Delta>2F-B`$.

Finally at $`b=2`$ all other systems are fixed. In an R system the first mean increment vanishes, so the mean pair weight is at most half the maximum triple weight. For A use two thirds. Thus the total is at most
```math
 m+\tfrac12(3C-D_3-m)+F/6\lt2C+q
```
since $`C+D_3+2q\ge3F/2-2\Delta>4F/3`$. This proves all the required inequalities.
