# Finite interfaces in all three full-rank triangle patterns

Use the simple quintic [nine-port triangle problem and its three coordinate patterns](THREE-COORDINATE-PATTERNS-FOR-AN-UNMARKED-TRIANGLE.md). All root edges must point out of $`z`$ and every cut with at least two vertices on both sides has width at least eight. The triangle $`T\subset A`$ is unmarked, $`M\subset A'=A\setminus T`$ are the four root owners on its side, and $`P\subset B`$ are the five other root owners. The three triangle neighborhoods have total rank six in the original matching problem. In a failure their nine external neighbors are distinct, by the [triangle transfer](THE-TRIANGLE-ALTERNATIVE-FOR-TWO-DISJOINT-ODD-CYCLES.md#matching-towards-the-triangle).

**For each of the three patterns, the reversed matching has rank three. A failed prescription has a partition into the root, the triangle, at most 81 exceptional bipartite pieces, and bipartite pieces of width eight admitting simultaneous orientations. At most 765 physical edges join the latter union to its exterior.** The exceptional pieces can still have arbitrarily many ordinary vertices under these bounds. Their boundary signatures must be compatible with the prescribed directions. For the third pattern the [forward matching](SWITCHING-UNMARKED-VERTICES-IN-THE-FOUR-MARK-PATTERN.md) already gives the sharper bounds of fourteen exceptional pieces and 114 edges.

## The five omitted matching rows

The [reversed matching](FIVE-INWARD-AND-FIVE-OUTWARD-PORTS-IN-A-TRIANGLE-PLANE.md#reserving-two-columns-and-reversing-the-matching) uses $`B_0=B\setminus P`$ as rows and $`A'`$ as columns. In patterns I and III any two vertices of $`P`$ can be discarded while matching the rest of $`B`$ perfectly to $`A'`$. In pattern II the sole failing pairs are those lying entirely in the three-space of the two coincident marks $`c,d`$ in the original quotient. That three-space contains at most three members of $`P`$. Indeed, take its full flat shore, consisting of its physical columns, the unmarked rows supported there, and $`c,d`$. Its width is nine by the [flat identity](THREE-OCCUPIED-LINES-IN-THE-FOUR-MARK-PATTERN.md#the-vertices-in-one-flat) and quintic degree count. Adding $`z`$ gives width $`18-2(2+p)`$ if $`p`$ of its columns belong to $`P`$. The three triangle vertices remain outside, so $`18-2(2+p)\ge8`$.

Thus in every pattern, even if one member of $`P`$ is specified to stay, two others can be discarded while matching all surviving $`B`$ vertices to $`A'`$. This matches all of $`B_0`$ and gives a three-dimensional quotient on $`A'`$ because $`|A'|-|B_0|=3`$. Use its representation by independent indeterminates on the edges of the bipartite graph, as in the [original representation](THREE-COORDINATE-PATTERNS-FOR-AN-UNMARKED-TRIANGLE.md#how-the-planes-and-lines-arise). Write $`N'(b)=N(b)\cap A'`$. The three additional surviving $`P`$ rows in a perfect matching give independent images of their generic row vectors in the quotient: the corresponding square submatrix is nonsingular by its matching. In particular $`N'(b)`$ has nonzero span for each $`b\in P`$. If any $`b\in B`$ has neighbor span of dimension three, the reversed matching orients the original graph. Hence in a failure every neighbor span has dimension at most two. Every such neighborhood contains at least three distinct physical vertices, even when its span has small dimension: a $`B`$ vertex owns at most one root edge and at most one triangle spoke.

For a subspace spanned by physical columns, the number of columns in it minus the number of baseline rows supported there equals its dimension, by the same flat identity. Here and below a row is supported in a space if all its physical neighbor columns lie there. A column is the image of an actual $`A'`$ vertex; different physical columns may now be zero or proportional.

## The low-dimensional parts occupy at most 38 boundary edges

Put all zero columns and all rows supported at zero in $`Z_0`$. Its two classes have equal size and it has no row from $`P`$. For a projective point, take its nonzero physical columns and all rows whose neighbor span is exactly that point. Keep this group $`Z_L`$ when either it has at least two columns or it contains a named row of $`P`$. Its number of columns exceeds its number of baseline rows by one, by subtracting the flat identity at zero from the identity at the point. Consequently the discarded one-column groups contain no rows. A retained group has at least two physical vertices. Write $`k_L`$ for its number of named rows, $`s_L`$ for its triangle spokes and $`e_L`$ for its edges from group rows to zero columns. Its cut has width

```math
                 5-3k_L+2(s_L+e_L)\ge8.
```

Every neighbor of its rows lies in this group, at zero, in the triangle or at the root, so the formula follows by degree counting. Write $`s_0`$ for the number of spokes at the rows in $`Z_0`$. After supplying its own rows, its zero columns have at most $`s_0`$ further incidences, since its classes are balanced. Hence $`\sum_L e_L\le s_0`$ and $`\sum_L s_L\le9-s_0`$. Each group consumes at least two of this total budget, so their number $`h`$ is at most four.

Let $`Z`$ be the union of $`Z_0`$ and the retained groups, with $`k`$ named rows, $`m`$ marked columns from $`M`$ and $`t`$ triangle spokes. There are $`h`$ more columns than baseline rows. Write $`a`$ for the number of edges from rows outside $`Z`$ into its columns. All ordinary neighbors in $`A'`$ of its rows belong to $`Z`$, so subtracting internal incidences at its two sides gives

```math
        a=5h-4k+t-m,\qquad
        |\partial Z|=a+k+m+t=5h-3k+2t\le38 .
```

## The remaining planes and their losses

Every remaining row belongs to the unique plane spanned by its neighborhood. There are $`n`$ such planes. Every remaining column is nonzero, belongs to no retained point group and has no proportional mate. Each has at least one neighboring remaining row and so belongs to a plane. For a plane $`W`$ let $`j_W`$ be the number of retained projective points in it. Its initial piece consists of all remaining columns in $`W`$ and all rows of neighbor span $`W`$. Write $`l_W,k_W`$ for its numbers of baseline and named rows. Subtracting the flat identities of zero and its point groups from that of $`W`$ gives

```math
            |\{\text{remaining columns in }W\}|=l_W+2-j_W .
```

Write $`s_W`$ for the triangle spokes of this piece's rows and $`a_W`$ for their links to columns of $`Z`$. All their other ordinary cross neighbors belong to its column set. Hence the initial width and sum of exceptional incidences are

```math
 p_W=10-5j_W-3k_W+2(s_W+a_W),\qquad
 E=\sum_W(s_W+a_W)=9-t+a=9+5h-4k-m\le29 .
```

Assign each remaining column to a containing plane in which it has the largest number of neighbors among the plane's rows. Let $`d_W`$ count columns lost by $`W`$. Each loss removes a quintic vertex with at most two incidences to those rows because different planes have disjoint row sets. Thus each loss reduces the width by at least one. We claim

```math
                         d_W\le p_W-8+3j_W .
```

The claim follows from the width-eight cut bound if the final piece has at least two vertices. Otherwise it consists of a single row, so its width is five; this proves the inequality if $`j_W\ge1`$. For $`j_W=0`$, a sole baseline row initially has three columns, and requires $`s_W+a_W\ge2`$ because it has five incidences. Its loss count is at most three and its initial width at least fourteen. A sole named row initially has two columns and requires $`s_W+a_W\ge2`$ after its root incidence, so its loss count is at most two and its initial width at least eleven.

Consider a plane with $`k_W=s_W=a_W=0`$. A row in the plane has five distinct remaining neighbors, so there are at least five columns and at least three baseline rows. Its initial width is $`10-5j_W\ge8`$, forcing $`j_W=0`$. Such a plane therefore loses at most two columns. Each lost column has exactly two neighbors in the plane's rows: removing only it gives width $`5+2b\ge8`$ where $`b\le2`$ counts these neighbors. Its final width is $`10-d_W`$. Call these planes unmarked in the rest of the argument.

## Bounding and orienting the pieces

There are at most $`5-k+E\le34`$ other planes. Summing the initial sizes and subtracting the number of remaining columns gives

```math
                   \sum_W d_W=2n-\sum_W j_W-(3-h).
```

Indeed globally there are three more columns than baseline rows, and $`Z`$ accounts for $`h`$ of the difference. In an unmarked plane the bound on losses was two. In the other planes use $`d_W\le p_W-8+3j_W`$. Summing these bounds and subtracting the exact total gives

```math
 \sum_{\text{unmarked }W}(2-d_W)
 \le 3-h-\sum_Wj_W-3(5-k)+2E
 =6+9h-5k-2m-\sum_Wj_W\le42 .
```

Thus at most 42 unmarked planes lose fewer than two columns. Their disjoint pieces have total width at most $`9\cdot42=378`$, since width ten costs two in this sum and width nine costs one. The other, marked planes have total final width at most

```math
 \sum_{\text{other }W} p_W
 \le10(5-k+E)-3(5-k)+2E
 =35-7k+12E\le383 .
```

An unmarked plane with two lost columns has equal final parts. Its rows match perfectly to the retained columns. Indeed the two lost columns are independent and span the plane. Among the initial remaining columns the space of relations has dimension $`l_W`$. The $`l_W`$ independent generic rows of the piece are relations there since none has an edge to $`Z`$. They therefore span all relations. The complementary minor after deleting the two independent columns is nonsingular, giving the matching.

In each such piece direct the matching from $`A'`$ to $`B`$ and all other internal and external ordinary edges from $`B`$ to $`A'`$. Every column sends once and every row receives once. Possible root edges go from $`z`$ into marked $`A'`$ columns, consistent with that count. Different pieces agree on common edges. These are the simultaneously orientable width-eight pieces.

The remaining bipartite pieces are the at most five low groups, the at most 34 other planes, and the at most 42 unmarked planes losing fewer than two columns. No edge of a balanced width-eight piece goes to $`Z`$: its rows have $`a_W=0`$ and the rows in $`Z`$ have all their $`A'`$ neighbors in $`Z`$. It has no triangle spoke or $`B`$ root owner. Thus only the four root edges to $`M`$, the width-378 total and the width-383 total can meet the balanced union from outside. This gives $`4+378+383=765`$. If there are no retained point groups, the same computation with $`h=0`$ gives at most six unmarked exceptions and fourteen other planes, and interface at most $`4+54+143=201`$. Finding compatible orientations inside the exceptional pieces would complete the original rooted prescription.
