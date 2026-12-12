# Leaving three positions for the end of an order

These selection facts apply to a nondecreasing supermodular weight W on a finite ground set V with $`W(\varnothing)=0`$. Write $`W(y\mid S)=W(S+y)-W(S)`$. We need small increments over a set of *fixed size*. Fix $`c>0`$.

**One position.** On at least three positions, either some x has $`W(y\mid x)\le c`$ for all other y, or there is a set of at most four positions of weight above $`2c`$.

Draw an arc from x to y when the inequality fails. If every vertex starts an arc, take one arc from a to b and one from b. If the latter ends outside the pair, the three positions cost more than $`2c`$ by supermodularity. Otherwise there is a two-cycle. Take an arc starting outside the pair. If it ends in the pair, follow it by the arc from that endpoint to get the same three-position conclusion. If it ends outside, we have disjoint pairs each of weight above c.

**Two positions.** On at least five positions with $`W(V)\le3c`$, there is a pair A with $`W(y\mid A)\le c`$ for every y outside A.

Call U safe if $`W(y\mid V\setminus U)\le c`$ for all y in U. Unions of safe sets are safe. Every triple contains a nonempty safe set. Indeed, while the current set is unsafe discard a position violating the inequality. Its addition to the complement costs more than c, precluding three discards.

Choose an inclusion-maximal I containing no nonempty safe set. Thus $`|I|\le2`$. For each x outside I, choose a safe set $`B_x+x`$ with $`B_x\subseteq I`$, possible by maximality. Form the union U of these sets for all but three of the x. For each of the three left over put
```math
 A_x=I\setminus(U\cup B_x).
```
Among them we can choose a nonempty set J with
```math
 \bigg\lvert\bigcap_{x\in J}A_x\bigg\rvert=|J|-1 .
```
Use a single empty set if available, or two with a one-element intersection. Otherwise all three are nonempty subsets of a two-element set with no two meeting in exactly one point. They must all be the full two-element set, so take all three.

Adjoin to U the sets $`B_x+x`$ for x in J. This safe union misses $`3-|J|`$ positions outside I and $`|J|-1`$ inside I. The two missing positions are the desired pair.

Both facts can be used after a prefix S has been fixed, by taking $`W(S\cup A)-W(S)`$ as a function of A on the positions left. In particular, from five candidates one can leave three with increments at most c over their entire complement if the weight remaining after fixing the noncandidates is at most $`3c`$. From four candidates the same holds with remaining weight at most $`2c`$, by the one-position fact.
