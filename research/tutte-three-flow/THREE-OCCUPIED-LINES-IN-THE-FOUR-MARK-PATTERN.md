# At most three of the six intersection lines contain a graph vertex

Use the [four-mark, three-plane triangle configuration](THREE-COORDINATE-PATTERNS-FOR-AN-UNMARKED-TRIANGLE.md) in its last row. The four marked vertices are the vertices of an abstract complete graph on four points. Its six edges index six independent coordinate lines. The plane belonging to a triangle vertex spans two opposite edges, and the space belonging to each mark spans its three incident edges. Each ordinary vertex $`b\in B`$ has a vector in the quotient used in that proof. Call an edge *occupied* if its line contains the vector of a physical $`B`$ vertex. Any two of those vectors are independent, so an occupied edge has a unique such vertex.

**At most three edges are occupied.** If exactly three are occupied, their three physical vertices have every incident edge in seven disjoint bipartite shores, apart from the shared vertices themselves. When the occupied edges form a triangle, six shores have width eight and one has width twelve. When they form a star or a path of length three, three shores have width eight and four have width nine.

## The vertices in one flat

Use $`U,B`$ for the two sides of the matching graph defining the quotient, with $`U`$ the unmarked vertices outside the triangle on its side. For a linear space $`W`$ spanned by physical vectors, let $`B_W`$ consist of all $`B`$ vertices whose vectors belong to it. Write $`U_W=\{u\in U:N(u)\subseteq B_W\}`$. Then

```math
                     |B_W|-|U_W|=\dim W .                       \tag{FL1}
```

Indeed, in the bipartite graph restricted to columns $`C=B\setminus B_W`$, deletion of any one column leaves its maximum matching size unchanged. Otherwise the rank formula of the [quotient representation](THREE-COORDINATE-PATTERNS-FOR-AN-UNMARKED-TRIANGLE.md#how-the-planes-and-lines-arise) would give that column zero rank increment over $`B_W`$. The vertices in $`U_W`$ have no neighbor in $`C`$. If the remaining rows cannot all be matched, choose a subset of them maximizing their positive matching deficiency. It has a neighbor in $`C`$. Removing that neighbor increases the deficiency by at least one, reducing the matching size by Hall's deficiency formula. Thus the matching number on $`C`$ is exactly $`|U|-|U_W|`$ and the rank formula proves (FL1).

Apply this to the three planes and four marked spaces, collectively called the seven flats. Each pair intersects in zero or one of the six coordinate lines. A physical vertex on a coordinate line lies in precisely three flats: its plane and the spaces of its edge's two ends. Every other vertex in a flat belongs only to that flat. The sets $`U_W`$ are pairwise disjoint, since their vertices have five distinct neighbors and no pair of flats shares two physical columns. Each of the seven named vertices also has at least one neighbor private to its own flat: a triangle vertex has three distinct cross neighbors and at most two shared columns in its plane; a marked vertex has four and at most three shared columns.

Form the seven disjoint shores $`Y_W`$ by taking $`U_W`$, the named vertex and all the private columns of $`B_W`$. Each shore contains at least two vertices. Restoring every shared column of $`W`$ to this shore gives width $`p_W=9`$ for a plane and $`p_W=12`$ for a marked space, by (FL1) and the [degree count TC1](THREE-COORDINATE-PATTERNS-FOR-AN-UNMARKED-TRIANGLE.md#how-the-planes-and-lines-arise). For a shared column $`b`$ in $`W`$, let $`n_{Wb}`$ count its physical edges to $`Y_W`$. All shared columns lie in the independent class $`B`$. Consequently, if $`J`$ is any set of shared columns in this flat and we restore all except $`J`$, the width is exactly

```math
             p_W-5|J|+2\sum_{b\in J} n_{Wb}\ \ge\ 8.           \tag{FL2}
```

The root and every other named vertex remain outside. Taking $`J=\{b\}`$ forces $`n_{Wb}\ge2`$ at its plane and $`n_{Wb}\ge1`$ at each of its two marks.

## Counting the fifth incidence

For each occupied edge $`e`$, four of the five incidences at its physical vertex are now assigned: two to its plane shore and one to each of its two marked shores. There is at most one additional incidence available to any of those three shores. If the two opposite edges of a plane are occupied, (FL2) applied to both gives at least five incidences to the plane, requiring one additional incidence. For a mark incident to $`s`$ occupied edges, (FL2) on those $`s`$ columns requires at least $`\binom{s}{2}`$ incidences in addition to its $`s`$ assigned ones. For $`s=0,1,2,3`$ the additional numbers are $`0,0,1,3`$.

Let $`k`$ be the total number of occupied edges. A pair of them either meets at a unique mark or is the pair of opposite edges of a unique plane. Summing the additional demands therefore gives $`\binom{k}{2}\le k`$, proving $`k\le3`$.

When $`k=3`$ every additional incidence is used, and all the local lower bounds are exact. No shared column has an edge to the root or to a vertex outside the seven shores. For a plane meeting $`s=0,1,2`$ occupied edges its disjoint shore has width $`9,8,9`$ respectively by (FL2). For a mark of occupied degree $`s=0,1,2,3`$ the widths are $`12,9,8,9`$. The triangle, star and path are the three isomorphism types of three edges in a complete graph on four vertices. Substitution gives the claimed seven disjoint cut widths.

The incidence inequalities (FL2) themselves allow every subset of at most three edges. Start with the four assigned incidences per occupied edge. For each pair assign one additional incidence from a member of that pair to the mark or plane where the pair meets. For two edges this takes one incidence. For three, orient a three-cycle on the occupied edges and use the tail of each directed pair, using each vertex's fifth incidence once. At a mark with three occupied edges this gives two incidences from every member; at a mark or plane with two it assigns one extra to that pair. All subset inequalities in (FL2) follow. These allocations certify feasibility for these inequalities only. Which graphs realize them and whether their shores can always be oriented together remain open.
