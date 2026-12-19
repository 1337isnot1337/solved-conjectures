# Triangle packing, surface genus, and the boundary matroid of a bipartite remainder

Let $`G`$ be a simple quintic graph on $`n`$ vertices. If $`G`$ has no three vertex-disjoint odd cycles and deleting $`a`$ vertices and $`b`$ further edges leaves a graph embeddable in Euler genus $`g`$, then

```math
 n\le 6a+2b+4g+16. \tag{TG1}
```

Thus a two-odd-cycle core on a fixed surface has order at most $`4g+16`$. In arbitrary genus, two disjoint odd cycles of total length $`t`$ in this case leave a bipartite remainder with at most $`3t`$ physical ports. A matrix on those ports encodes exactly the orientations of the remainder having divergence $`+3`$ on one bipartition class and $`-3`$ on the other. A nonzero minor compatible with the cycles gives a nowhere-zero three-flow. Two disjoint triangles need at most eighteen port columns.

## A genus bound on triangle packing

In the graph after the specified deletions choose any inclusion-maximal family of $`k`$ vertex-disjoint triangles. Delete their vertices too, obtaining a triangle-free graph $`K`$. Let $`U`$ consist of the $`a`$ original vertices and the $`3k`$ triangle vertices. Put $`e_*=|E(G[U])|-3k\ge0`$, and let $`b'`$ count the specified deleted edges with both ends outside $`U`$. Quintic regularity gives

```math
 |E(K)|=\tfrac52 n-5(a+3k)+3k+e_*-b'.
```

When $`|V(K)|\ge3`$, the simple triangle-free surface bound gives $`|E(K)|\le 2|V(K)|-4+2g`$. Indeed, join components in the surface by new bridges, preserving triangle-freeness. In the resulting connected graph every facial boundary walk has length at least four. A length-two walk could only double an edge with both ends of degree one, and a length-three walk would form a triangle. Euler's inequality gives the bound also for a noncellular embedding. Substitution yields

```math
 n+2e_*\le6a+2b'+12k+4g-8. \tag{TG2}
```

When $`|V(K)|\le2`$, use $`n\le a+3k+2`$. Since $`n\ge6`$, this implies $`a+3k\ge4`$ and hence $`5a+9k\ge10`$. Thus $`n\le6a+2b+12k+4g-8`$ in every case. Three triangles would already give three disjoint odd cycles, proving TG1.

Taking $`a=b=0`$, every maximal triangle packing contains at least $`\lceil(n+8-4g)/12\rceil`$ triangles. In TG2 one can even use the Euler genus of the final triangle-free $`K`$, since the embedding is needed only after the triangles are removed.

## A matrix on the physical inward ports

Let $`S`$ be any vertex set for which $`H=G-S`$ is bipartite. Fix its bipartition $`A,B`$, including a choice on each disconnected component. Regard cut edges as distinct ports of $`H`$, with owners in $`A`$ or $`B`$. Denote the port sets by $`P_A,P_B`$ and their sizes by $`p_A,p_B`$. Call an orientation canonical if every vertex of $`A`$ has exactly one incoming edge and every vertex of $`B`$ exactly one outgoing edge, counting ports. This prescribes divergence $`+3`$ on $`A`$ and $`-3`$ on $`B`$.

Construct a matrix over a rational function field with rows $`A\sqcup P_B`$ and columns $`B\sqcup P_A\sqcup P_B`$. Each internal edge $`ab`$ contributes a variable to entry $`(a,b)`$. For an $`A`$-port $`p`$ at $`a`$, place a variable in $`(a,p)`$. For a $`B`$-port $`p`$ at $`b`$, place separate variables in $`(p,b)`$ and $`(p,p)`$. Use independent variables throughout and zeros elsewhere.

For a proposed inward set $`J`$, take all rows and the columns $`B\sqcup J`$. A nonzero square determinant is equivalent to a perfect matching of these rows and columns, since distinct matchings give distinct monomials. An inward $`A`$-port must match its owner. An inward $`B`$-port forces its column and private row to match each other. At an outward $`B`$-port the private row must match its owner. On the remaining owners the matching uses precisely the internal edges directed from $`B`$ to $`A`$. Every owner is covered once by a minority incidence. Conversely every canonical orientation gives this matching.

At least one such determinant is nonzero. Add a private leaf for every port and take a proper five-edge-colouring of this bipartite graph. To see existence, add vertices to equalize side sizes and pair unused degree slots across the sides, forming a five-regular bipartite multigraph. Hall's theorem gives a perfect matching, and iteration gives five colour classes. Every original owner has degree five, so each colour covers it exactly once. Taking the edges of one colour as the minority incidences gives a canonical orientation. In particular the original matrix has full row rank and all columns $`B`$ are independent.

Quotient the column space by the span of $`B`$ and keep the port columns. This produces a matrix $`L`$ with $`p_A+p_B`$ columns and rank

```math
 r=|A|-|B|+p_B=\frac{p_A+4p_B}{5}, \tag{TG3}
```

using $`5(|A|-|B|)=p_A-p_B`$. A set $`J`$ is a canonical inward set **if and only if** its columns form a basis of $`L`$. This includes rank zero with the empty basis. Thus canonical feasible inward sets obey basis exchange. Reversing a flow realizes their complements under the reversed divergence prescription.

The field can be bounded independently of the size of $`H`$. Put $`p=p_A+p_B`$ and choose any finite field $`\mathbb F_q`$ with $`q>\binom{p}{r}`$. Before taking the quotient, multiply the full determinants for all feasible sets $`J`$ over this field. Each factor is a nonzero polynomial in every characteristic by the distinct matching monomials. Each variable occurs in just one matrix entry, so its degree in the product is at most the number of bases, hence strictly less than $`q`$. A nonzero polynomial of individual degrees below $`q`$ has a nonzero value on the full field grid. To see this, view the polynomial in the last variable, specialize the other variables by induction so that one nonzero coefficient survives, and apply the univariate root bound. At such a specialization all feasible determinants survive and all infeasible determinants remain zero. Quotienting by $`B`$ now gives the exact boundary matroid over $`\mathbb F_q`$. Normalize any basis to the identity. The pivot labels and at most $`r(p-r)`$ further field elements encode all canonical boundary tests.

## Two odd cycles and a bounded interface

If $`C_1,C_2`$ are disjoint odd cycles of total length $`t`$ with no third disjoint from both, take $`S=V(C_1)\cup V(C_2)`$. Then $`H`$ is bipartite. With $`q=|E(G[S])|\ge t`$, there are $`5t-2q\le3t`$ cut edges and $`5t-q\le4t`$ total edges meeting $`S`$. Orient these latter edges, including all chords and edges between the cycles. Check divergence zero modulo three on $`S`$ and take the cut edges directed into $`H`$ as $`J`$. Whenever $`J`$ is a basis, the minority matching completes a nowhere-zero three-flow. Conversely every such flow with the prescribed interior divergences is detected. The number of tests is at most $`2^{4t}`$ independently of the interior size. Each basis query can also be answered by bipartite matching on the original support.

For $`t=6`$ the bounds are eighteen columns and at most $`2^{24}`$ tests. Up to labelled matroid and labelled incidences on $`S`$, only finitely many canonical tests arise for each fixed $`t`$. Failure excludes the chosen canonical extensions. Other interior divergence prescriptions may still give a three-flow. The [two-cycle theorem for the original minimum](TWO-VERTEX-DISJOINT-ODD-CYCLES-IN-THE-MINIMUM.md) supplies a pair in a minimum counterexample. Its total length in arbitrary genus remains unbounded by these arguments.

With at most eighteen ports one has $`\binom{p}{r}\le\binom{18}{9}=48620<3^{10}`$. Thus the pivot labels and **at most 81 elements of the fixed field** $`\mathbb F_{3^{10}}`$ suffice, including for bipartite remainders of unbounded order.

For example, in $`K_{5,5}`$ with sides $`a_0,\ldots,a_4`$ and $`b_0,\ldots,b_4`$, replace $`a_0b_0,a_1b_1`$ by $`a_0a_1,b_0b_1`$. The triangles $`a_0a_1b_2`$ and $`b_0b_1a_2`$ are disjoint, and every odd cycle uses a replacement edge. Removing the triangles leaves $`K_{2,2}`$ with three ports per owner. Classifying the distinct bases by zero, one or two internal minority edges gives $`3^4+4\cdot3^2+1=118`$ bases on twelve ports. The two perfect matchings of the remainder give the same inward set when there are two internal minority edges. For a global certificate, orient $`a_0a_1`$ toward $`a_1`$ and $`b_0b_1`$ toward $`b_1`$. Direct $`b_1a_0,b_2a_2,b_3a_3,b_4a_4`$ toward their $`a`$ endpoints and every other cross edge toward its $`b`$ endpoint. These choices give exactly one incoming edge at every $`a`$ and one outgoing edge at every $`b`$.
