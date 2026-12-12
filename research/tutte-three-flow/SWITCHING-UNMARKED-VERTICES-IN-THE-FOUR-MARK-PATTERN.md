# Switching an unmarked vertex reduces the four-mark triangle case to fourteen exceptional pieces

Use the [unmarked triangle at nine equal outward root ports](THREE-COORDINATE-PATTERNS-FOR-AN-UNMARKED-TRIANGLE.md), with $`\rho(R)=6`$ and the three triangle neighborhoods spanning independent planes $`V_i`$. Write $`M`$ for the four marked vertices of $`A`$ outside the triangle, $`U`$ for the unmarked vertices of $`A`$ outside it, and $`N(u)\subset B`$ for the ordinary cross neighbors. The graph is simple, all ordinary vertices are quintic and every cut with at least two vertices on each side has width at least eight.

**If any unmarked vertex $`u\in U`$ has $`\rho(N(u))\ge4`$, the prescribed flow exists.** More generally, in a failing graph each neighbor span of rank three is a sum of one line in each triangle plane. These triples of lines intersect all four marked triples and each other in at least one coordinate.

In the case where the marked triples are the three perfect matchings of four points, every unmarked vertex lies in one of the four marked spaces or in a plane of rank two. The physical graph then splits into the root, at most fourteen exceptional bipartite pieces of width at most twelve, and a union of balanced bipartite pieces of width eight. All balanced pieces admit simultaneous orientations respecting the root. The union of those pieces has at most 114 boundary edges. This gives an explicit choice of boundary directions for attempting the remaining gluing. Extension in the exceptional pieces with those directions is a further condition.

## Matching after switching a row

In the original matching, each $`u\in U`$ needs one incoming edge from $`B`$, and each $`B`$ vertex has one outgoing edge. A switched $`u`$ needs four incoming edges, giving it outdegree one. A switched mark $`h\in M`$ needs three incoming edges from $`B`$ in addition to its incoming root edge. Thus either choice uses three additional $`B`$ senders.

For a set $`J\subset U`$ remove its baseline rows and use the rank $`\rho_{-J}`$ for the matching on the other rows. For a set of columns $`L\subseteq B`$, put $`J_L=\{u\in J:N(u)\subseteq L\}`$. Then

```math
                    \rho_{-J}(L)\ge \rho(L)+|J_L|.               \tag{SW1}
```

Indeed, adjoining the rows $`J_L`$ to any test set in $`U\setminus J`$ leaves its column union with $`L`$ unchanged and increases its cardinality by $`|J_L|`$. In the case $`J_L=J`$ there is equality, by removing $`J`$ from a minimizing test set for $`\rho(L)`$. Reinsert the switched rows as groups of four slots in their original neighborhoods. Slots assigned to different $`B`$ vertices use distinct edges.

Consider a switched vertex $`v\in U\cup M`$ with $`\rho(N(v))\ge3`$. Assign three additional $`B`$ senders to $`v`$, and three to the union of two triangle neighborhoods $`R_j\cup R_k`$. That union already has rank four. If $`\rho(N(v)\cup R_j\cup R_k)=6`$, (SW1) verifies Hall's inequalities for each slot group and their union, including the fourth slot when $`v\in U`$. Every $`B`$ vertex is matched. The remaining triangle vertex has its three spokes outgoing. The [triangle transfer](THE-TRIANGLE-ALTERNATIVE-FOR-TWO-DISJOINT-ODD-CYCLES.md#matching-towards-the-triangle) orients its internal edges. Similarly, for two distinct vertices $`v,w\in U\cup M`$ with individual ranks at least three and joint rank six, give both three additional $`B`$ senders, using (SW1) also when both were ordinary matching rows. Now all triangle spokes are outgoing and the triangle can be oriented cyclically. Both matchings realize the original nine outward root signs.

It follows that in a failure, for each such $`v`$ the projection of its neighbor span into any single $`V_i`$ has dimension at most one: otherwise its sum with the other two planes has dimension six. Since the span has rank at least three, it equals the direct sum of three lines. Any two of the resulting triples must agree somewhere by the two-vertex test. Every $`u\in U`$ has rank at least two since it has five distinct neighbors and any two physical columns are independent.

## The planes containing the remaining physical rows

In the perfect-matching pattern label the two marked lines in each coordinate by zero and one, so that the four marked triples are the four binary words of even parity. A triple using a new line in any coordinate cannot meet all four: in each of the other two coordinates a line meets at most two marks, and if both meet two then the two pairs intersect in one mark. A binary triple of odd parity misses its even-parity complement. Thus every rank-three switched triple coincides with one of the four marked spaces.

Begin with the seven flats consisting of those four spaces and the three triangle planes. For each unmarked vertex whose neighbors lie in none of them, add the plane $`W=\mathop{\mathrm{span}}N(u)`$, counting each distinct plane once. Let $`n`$ be the number added. Recall $`B_W`$ is the set of all physical columns in the flat and $`U_W`$ the set of all unmarked rows supported there. By the [flat identity FL1](THREE-OCCUPIED-LINES-IN-THE-FOUR-MARK-PATTERN.md#the-vertices-in-one-flat), $`|B_W|-|U_W|=\dim W`$. Different flats intersect in at most a line and so share at most one physical column. Their $`U_W`$ partition $`U`$. Every $`b\in B`$ belongs to at least one flat, since it has an ordinary neighbor in $`U\cup M\cup T`$. Denote its number of memberships by $`m_b`$. Comparing the sum of the flat ranks to $`|B|-|U|=6`$ gives

```math
                   \sum_{b\in B}(m_b-1)=12+2n.                 \tag{SW2}
```

An added plane gives an actual bipartite shore $`U_W\cup B_W`$ of width ten: every $`U_W`$ incidence is internal and there are two extra $`B_W`$ vertices. For any two distinct columns of $`B_W`$, its rows match perfectly onto all the other columns. To see this, the relations on the columns in $`B_W`$ have dimension $`|B_W|-\dim W=|U_W|`$. They are exactly the span of the independent rows supported there. The chosen pair of columns is a basis of the rank-two quotient; the generic matrix on the remaining columns is therefore nonsingular and supplies the matching. In particular, any two ports of the full plane with distinct owners can point outwards with all eight other ports inwards. Use the matching as the unique outgoing edge at each other $`B_W`$ vertex, and the selected port at each of the reserved vertices. Every $`U_W`$ vertex has one incoming edge. Reversal gives the opposite prescriptions.

## Bounding the exceptional pieces and their interface

Assign each $`b\in B`$ to a containing flat in which it has the largest number of incident edges to $`U_W`$ and, in an original flat, to its named vertex. Break ties arbitrarily. If $`b`$ is lost by a flat, at most two of its incidences go to that flat's $`A`$ side: another flat has at least as many and the $`A`$ sides are disjoint. The ordinary pieces now partition all ordinary vertices. Each consists of its $`U_W`$ rows and assigned columns, together with its named vertex if it has one.

Removing lost columns with incidence counts $`a_b\le2`$ decreases the original width by $`\sum_b(5-2a_b)`$. The remaining shore has width at least eight. For the original flats even removing all lost columns keeps at least two vertices: each named vertex has at least one row in its flat as well, by (FL1) and its three or four distinct neighbors exceeding its rank. An added flat contains five distinct neighbors of one row and consequently at least three rows by (FL1). The root and another named vertex are outside these cuts. Applying the same bound after removing a single lost column in an added plane gives $`10-5+2a_b\ge8`$, so exactly two of its incidences go to that plane.

Thus each triangle plane loses at most one column, each marked space at most four, and each added plane at most two. Let $`e_0,e_1`$ count the added planes losing zero and one, respectively. The losses over all flats equal (SW2); comparing them with the maximum $`3+16+2n`$ gives

```math
                           2e_0+e_1\le7.                        \tag{SW3}
```

Every other added plane loses precisely two columns. Its disjoint shore has equal parts and width eight, with four ports on each side. The original matching after reserving its two lost columns is a perfect matching of this shore. Orient the matching $`B\to A`$ and all its other internal and exterior cross edges $`A\to B`$. A root edge into this shore always has owner in $`B`$; direct it $`z\to B`$. All remaining incidences at $`B`$ are incoming, so its outdegree is one. No $`U`$ row is adjacent to the root, and its one matching incidence is incoming, so its outdegree is four. These assignments agree along every edge between two such shores. Each individual piece also accepts any single designated outgoing port with the other seven incoming by the [balanced eight-port bipartite matching argument](ONE-VERTEX-CANNOT-HIT-THE-ODD-CYCLES-AT-NINE-PORTS.md#the-eight--and-nine-port-bipartite-cells). Each side has an internal neighbor at every vertex by the perfect matching.

The exceptional pieces are the seven original flats and the $`e_0+e_1\le7`$ remaining added planes. Their widths are at most twelve. The original seven lose $`12+2e_0+e_1`$ columns altogether by (SW2). Each such loss decreases their total width by at least one from its initial value $`3\cdot9+4\cdot12=75`$. An exceptional added plane has width ten or nine according to whether it lost zero or one column. Hence the sum of exceptional widths is at most $`63+8(e_0+e_1)\le119`$. This counts all three triangle edges twice, since their endpoints belong to distinct named pieces. It counts the four root edges into the marked vertices once. None of these ten incidences meets the union of balanced pieces. At most five other root edges can meet that union. Its total boundary therefore has size at most $`119-10+5=114`$.

With the simultaneous matching orientation on the balanced union, every prescribed ordinary edge across its boundary goes from $`A`$ to $`B`$. All original root edges still point outwards, including those directly into exceptional pieces. Finding compatible traces on the exceptional pieces would now give the required full orientation. The argument allows their interiors, and the number of balanced pieces, to be arbitrarily large; it leaves that final extension open.
