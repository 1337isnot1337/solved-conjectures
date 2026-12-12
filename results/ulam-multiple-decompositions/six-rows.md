# Four inputs on six positions at the transition

We verify the [critical estimate with two fewer inputs than positions](two.md) at $`q=5`$. Here
```math
 C=19,\qquad F=25,\qquad
 D_3\ge13/2,\qquad D_4\ge39/4,\qquad D_5\ge32/3 .
```
Indeed (2) there applies verbatim, with the same lifting, sunflower and four-set arguments. The cost bounds in (3) there hold. For its last inequality we use instead
```math
 4q+3D_4\ge197/4>2F-q .
 \tag{1}
```

## The row choices

Apply [the row construction](two-rows.md), through the three numbered observations. The same proofs apply. To check the key comparisons explicitly, each mark in an R system costs at least $`B=23/2`$ apart from the sole possible triple with $`x_i>25/2`$. A mark of size five costs at least $`47/3>27/2`$. For multiple triple marks the other systems would have to supply at least $`59/2`$, whereas off column one the displayed bounds there are at most 23 in the ordinary case and $`41/2`$ in the single positive pair case. Thus every failure at multiple triple marks requires column one. There are three R systems and at most one system with a size-five mark, so two rows can again be taken with positive terminal increments.

Here are the modifications to the remainder of the row construction.

* If the union of multiple marked triples is all six positions, there are exactly two and they are disjoint by observation 1. Take a row in one, placing a mate outside that triple in column one. This settles both constraints. Its terminal increment is positive by the mark cost. If the union is smaller or there is also a four-set mark, the previous choices apply.
* For the final arrangement of a single marked four-set followed by a marked triple in a different input, count the unarranged input at its maximum **column** triple weight. The row of this input is in a mark of cost at least q. Its complement therefore weighs at most $`F-q`$. Charging this column maximum in place of three quarters of the four-set maximum loses at most $`(F-q)/4`$, since the column maximum is bounded by both the four-set maximum and $`F-q`$. This is enough by (1) in place of the last bound in (3) of the critical estimate. Even excluding the first column, four columns remain for averaging. The final triple placement is unchanged.

## Multiple marked four-sets

Suppose i has several marked four-sets. There is no triple mark here, and $`M_i(3)\le2`$. We arrange every other input **before** i. If a single marked triple through its row still needs to be placed in one of them, take a pair minimizing the sum in the fixed systems and count i at $`M_i(2)`$. Compared with two thirds of $`M_i(3)`$ this loses at most $`2/3`$. The averaging argument for a single marked triple has margin at least $`(2D_3+3q-F)/3\ge1`$. This allows us to complete all the other orders, still respecting the one-column requirements.

Take a row in one of the marked four-sets. Its terminal increment is positive and (2) of the row construction is free in i. Call a triple of columns dangerous if its weight summed over the other three systems is at least $`3C+q-(F/2+1)=97/2`$. Since every marked four-set weighs at most $`F/2+1`$, only dangerous triples could lead to failure. Any two dangerous triples meet in at least two columns. Otherwise by supermodularity their weights would sum to at most
```math
 3F+C=94\lt97 ,
```
since a singleton in the common columns weighs at most C across the other systems.

On the five columns the pairs complementary to dangerous triples therefore meet pairwise. They lie in a star or triangle, as follows by taking two intersecting pairs and considering any pair avoiding their common endpoint. In either case there exist two disjoint pairs complementary to **safe** triples. For a star use a perfect matching of the four columns outside the centre. For a triangle pair two of its columns to the two outside columns.

The complements of distinct marked four-sets in their common union U are disjoint by observation 1. If U has six positions, the marks through the row have pairwise disjoint two-position complements in the five nonrow positions. Map these complements to the disjoint pairs just found.

If U has five positions, every mark omits the position outside U. Use the [shared-position argument](two-rows.md). A system with largest triple maximum H satisfies $`H\ge F-4`$, and every dangerous triple that can cause a failure with any of the marked four-sets must have weight at least $`F-4`$ there, by the bound $`D_3\ge C-H/2`$. The intersection of such triples has weight at least $`F-16=9`$. Put the outside position in a corresponding column. If there are no such triples, any arrangement works. This proves all the required row bounds.

## The link case

The [exceptional link argument](two-links.md) also works with five positions per link. When multiple marked triples in a remaining link cover all five positions, their complements in the union are disjoint pairs, so there are only two such triples and they intersect in one position. Choose a row in one outside the other. As before, this occurs in at most one link. Arrange its pair of mates last by averaging, using $`2E_3+3q\ge 2D_4+15>25`$. All remaining estimates use the same strict margins. This completes the proof in the critical window.
