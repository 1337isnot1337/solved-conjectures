# Testing three coefficient edges at once

This strengthens the pole count at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/pole-count.md . We use its notation for the active points, orders, heights and contacts. Only the argument through the same-sign equality case is needed.

**Theorem.** Let $`F`$ be a real homogeneous quadratic form of rank at least three with a strictly positive zero. If the normalized signed complex planar equations of https://github.com/1337isnot1337/solved-conjectures/issues/3048 have an infinite geometric generic fibre on $`F=0`$, then after scaling and deleting isolated labels, its coefficient graph has **exactly two connected components**. Both are triangle-free, with coefficients $`+1`$ on one and $`-1`$ on the other.

The paper at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/quadrics.md gives the graph conditions except for the number of components. Suppose that there are at least three. Pick edges from three different components with two of one sign and the third of the other sign. Call the pairs of labels $`A,B,D`$, each with indices 1 and 2. After rescaling, the restriction of $`F`$ to these six labels is

```math
 m_{A_1}m_{A_2}+m_{B_1}m_{B_2}-m_{D_1}m_{D_2}.
```

The four-label arguments at each active point still apply to any two pairs. All six have $`a_i+b_i=-g`$. The four labels in $`A,B`$ have the same $`a_i`$ and give precisely one left and one right contact forming a path of length two.

## A simultaneous valuation

At any active point where **all six** $`a_i`$ coincide, we will show that all contacts between labels from different pairs among $`A,B,D`$ must be in the same column.

Use order at this point first. In the mass valuation give the outside labels the initial successive basis values as before. For the remaining coordinates use four independent parameter values on $`x_A,x_B,x_D,s`$, with an independent transcendental unit $`t`$ of value zero in the residue field. Take

```math
 m_{A_1}=x_A,\quad m_{A_2}=st/x_A,\quad
 m_{B_1}=x_B,\quad m_{B_2}=s/x_B,\quad
 m_{D_1}=x_D .
```

Solve $`F=0`$ for $`m_{D_2}`$. This is a linear equation since squares do not occur. The leading term of the solution is $`s(t+1)/x_D`$ since all terms involving outside masses have strictly higher initial values. These choices realize the mass function field, since the masses apart from $`m_{D_2}`$ are algebraically independent and $`F`$ is irreducible. In particular the six mass values are distinct. The relations among all mass values have coordinates

```math
 (p,p,q,q,r,r),\qquad p+q+r=0
```

on the six labels and zero outside. The residue of the associated mass monomial is $`t^p(t+1)^r`$.

Form the graph of full depth classes as in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/four-label-relations.md . Use its depth and subclass balances. We call a cycle simple throughout.

## The ordinary forest

An ordinary cycle can contain no outside label, by projection through the first such label as in the four-label argument. Suppose all six $`a_i`$ equal $`a`$. An ordinary selected pair among them has distance order $`g`$, hence a contact. It is a contact in just one column, by the previous four-label tests applied at this same point. A left contact then has first-coordinate depths $`a+3g,-g-a`$ and a right contact has depths $`a,2g-a`$. Thus an ordinary cycle uses only one contact column.

In either column, equality of leading coordinates partitions the six labels. No class can have more than three labels, since it could not include two members of one pair and a member of another pair by the four-label test. A class of size three has one member of each pair. There is at most one such class since $`A,B`$ together have just one contact in this column. Thus the available ordinary pairs consist of at most three disjoint edges, or a triangle and at most one further disjoint edge.

Two parallel ordinary edges are impossible. If they meet in a body, their other two mass values would be equal. If they are disjoint, all four labels lie in the same classes at the two full depths. The two body pairs have equal mass-value sums, and the two smallest mass values have strictly smaller sum, violating the ordinary upper bound.

A cycle therefore requires the triangle and the fourth edge. Give its edges alternating signs. Among the three triangle edges two have one sign and one has the other. Up to reversing all signs, the signed incidence vector has entries $`2,0,0`$ on the triangle, $`-1,-1`$ on the fourth edge and zero at the last body. This cannot be a mass relation, since the entry 2 occurs just once. The ordinary subgraph is a forest.

## The full graph

We use the cycle space over the two-element field, with addition by symmetric difference. On a cycle the two edge types balance separately by the first coordinate. The signed vector $`h_i=2\Delta_i-s_{0i}`$ is a mass relation, where $`\Delta_i`$ is the signed ordinary incidence count and $`s_{0i}`$ is the auxiliary sign, zero when absent. Reducing the relation modulo two shows that the auxiliary set consists of two whole pairs out of $`A,B,D`$, since the empty set is impossible. Restriction to the auxiliary edges injects the cycle space into the two-dimensional space of even selections of whole pairs. Indeed the kernel would be an even subgraph of the ordinary forest.

The dimension cannot be one. In this case the entire nonempty graph would be a single cycle, since every edge is on a cycle. At its degree-two vertices the alternating product of the metric identities gives residue $`\pm1`$ for the monomial with exponents $`h_i`$, as in the four-label argument. This would say $`t^p(t+1)^r=\pm1`$, which forces $`p=r=q=0`$, impossible for a cycle with auxiliary edges.

The dimension is therefore two. There are three nonzero cycle vectors, each a simple cycle. In fact two edge-disjoint simple cycles are impossible, since any two of the nonempty auxiliary selections meet. An even subgraph decomposes into edge-disjoint cycles. It follows also that the graph is connected after discarding unused vertices, and that all six auxiliary edges occur.

Every edge is in exactly two of the three cycles, since membership in that edge is a nonzero linear functional on the cycle space. Name the cycles by their pairs $`AB,AD,BD`$. Mark an edge $`A`$ if it is in $`AB,AD`$, and analogously for $`B,D`$. Each auxiliary edge is marked by its own pair. At a degree-two vertex the two marks agree. In particular a contact between different pairs requires a vertex of degree at least three, since a contact forces the two auxiliary edges to share that vertex.

The sum over vertices of degree minus two is two, by connectedness and the cycle dimension. If just one vertex has degree four, every contact between pairs must use this vertex, so all are in one column. Otherwise two vertices have degree three. At either of them every cycle uses exactly two incident edges, since there are six incidences of cycles with edges at the vertex and a cycle uses at most two. Thus each mark occurs once there.

The edges of each mark form a path between the two degree-three vertices. For a given mark only those two vertices have degree one, all other used vertices have degree two and a closed component is impossible since it would use at most one auxiliary pair. This path contains exactly the two auxiliary edges of its mark. Both of these have lower height $`a`$ and upper height $`a+3g`$. The ordinary edges preserve height, so the two steps along the path go in opposite directions. The two degree-three vertices therefore have equal height. A vertex where auxiliary edges meet has height $`a`$ on the left and $`a+3g`$ on the right. All contacts between different pairs must consequently occur in the same column. This proves the assertion at every point where the six lower heights agree.

## Global contradiction

Apply the original four-label test to $`A,D`$. Three or more contacts would give a four-auxiliary cycle, with neither coefficient edge itself a contact. Thus all the contacts would be between the two different pairs, with both columns represented. They connect the four labels, so their lower heights would agree, and those of $`B`$ agree as well by the same-sign result for $`A,B`$. This contradicts the assertion just proved. Hence at most two contacts occur on $`A,D`$.

The same divisor count as for two same-sign edges now applies. The product of the six distances on $`A,D`$ has nonpositive order at every point and hence order zero everywhere. At active points there are exactly two contacts and the four remaining distances have order $`-g/2`$. In particular all four $`a_i`$ agree since unequal heights would give order $`-2g`$ on cross-height pairs. Thus **all six** lower heights agree at every active point.

Finally, for $`A,B`$ the two contacts occur in different columns. They cannot both be between pairs, by the simultaneous valuation. At least one must be internal to $`A`$ or to $`B`$ at every active point. But each internal contact has probability $`1/3`$ in the pole count, so together they cannot cover all the active points. This contradiction proves the theorem.

## Excluding an induced four-vertex path

**Corollary.** Both components must be complete bipartite. Thus every real mass quadric of rank at least three with a strictly positive zero has generic signed planar finiteness, except possibly a rank-four relation equating products of sums on four pairwise disjoint groups.

Suppose a component has an induced path on four vertices. Label its consecutive vertices $`A_1,A_2,B_1,B_2`$. Take an edge $`D`$ from the opposite component. On these six labels the restriction differs from the one above by a single extra term $`m_{A_2}m_{B_1}`$.

The four-label test for $`A,B`$ still applies. The sum of their two edge monomials is an exposed Newton edge of the restriction, by giving the middle vertices weight 1 each and the endpoints weight 0. The extra monomial has weight 2 and the other two have weight 1. The local argument and same-sign count use only this exposed edge, the ordinary forest, the four auxiliary labels and the residue of the edge root. They are unchanged. The tests involving $`D`$ are unchanged too.

For the simultaneous valuation, assign the four independent parameters values with first retained coordinates

```math
 v(x_A)=0,\qquad v(x_B)=1,\qquad v(x_D)=0,\qquad v(s)=1
 \quad\text{in that coordinate.}
```

Complete this nonzero row to an invertible rational matrix to keep the four values independent. Such values are realized by parameter monomials in independent variables with successive basis values, allowing common-denominator roots. The extra monomial then has higher value than the other three, so the leading term for $`m_{D_2}`$, the relations on mass values and the residue calculation remain unchanged. The entire argument gives the same contradiction.

Finally a connected triangle-free graph with no induced four-vertex path is complete bipartite. Choose a vertex $`v`$. Every vertex has distance at most two from $`v`$, by considering shortest paths. The neighbours form an independent set. Every vertex at distance two is adjacent to all the neighbours, since one missing adjacency together with a present one would give an induced four-vertex path through $`v`$. No two vertices at distance two can be adjacent, by triangle-freeness. This gives the two parts. Each complete bipartite component has adjacency rank two, and expanding its edge sum gives the product of its two part sums.
