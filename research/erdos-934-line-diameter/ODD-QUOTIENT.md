# A canonical quotient at odd girth seven

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7648655771) · [Regular graphs at girth six](GIRTH-SIX.md) · [Sources](SOURCES.md) · [Checks](check_odd_quotient.py)

## The quotient theorem

Let $`G`$ be a finite connected simple graph with an edge, no triangles or 5-cycles, and line graph diameter at most three. Four-cycles are allowed. Say two vertices are equivalent if there is **no walk of length five** between them.

**Theorem.** This is an equivalence relation. The graph $`H`$ on the classes, adjacent when there is an edge between them, has girth at least six, diameter at most three and line graph diameter at most three. Every pair of distinct vertices of $`H`$ is joined by a walk of length five. The projection $`G\to H`$ has the following properties.

1. It is locally surjective. Each vertex has a neighbor over every neighbor of its image.
2. For any two-edge path with distinct ends in $`H`$, every prescribed pair of vertices over its ends has a common neighbor over its middle vertex.
3. Any homomorphism of $`G`$ to a simple graph without triangles or 5-cycles has image of order at least $`|V(H)|`$. In particular $`H`$ is a core, meaning that every endomorphism is an automorphism.

For bipartite $`G`$ the graph $`H`$ is a single edge. Otherwise every two-edge path in $`H`$ with distinct ends lies on a 7-cycle. The following classifications hold in this case.

* If $`H`$ is regular, it is $`C_7`$ or the odd graph $`O_4`$.
* If $`H`$ has minimum degree two, it is $`C_7`$ or the 12-cycle with three opposite chords joining the six vertices at even positions.

The two classifications concern the quotient. They impose no regularity on $`G`$ itself. The [full classification](ODD-CORES.md) proves that there are no irregular quotients of minimum degree at least three.

## Proof of the quotient theorem

Write $`S_x`$ for the set reached from $`x`$ in exactly two steps, including $`x`$. There is no closed odd walk of length at most five. In particular each $`S_x`$ is independent and the ends of a three-step walk have no common neighbor. For any edge $`xy`$ the union $`S_x\cup S_y`$ meets every edge. Indeed some endpoints are at distance at most two, and for distance one we can first switch the starting endpoint and traverse that edge. The graph diameter is at most four.

**Transitivity.** The relation is symmetric and reflexive. Suppose $`x`$ and $`z`$ are both equivalent to $`y`$ but there is a walk $`x\,a\,b\,c\,d\,z`$ of length five, in that order. Any edge incident with $`y`$ must have an endpoint reaching $`b`$ or $`c`$ in exactly two steps. Thus one can get from $`y`$ to one of them in two or three steps. A three-step walk to $`b`$ extends to a five-step walk to $`x`$, and one to $`c`$ extends to $`z`$. A two-step walk to $`b`$ extends to $`z`$, and one to $`c`$ extends to $`x`$. All cases are impossible.

**Uniformity between classes.** If two vertices at distance four admitted a five-step walk, its first and last edges would force a two-step walk between the first and last internal vertices. These already have a three-step walk, impossible. Thus any two vertices in different classes are joined by a walk of length two or three, exclusively. The type is unchanged by changing one endpoint within its class, since otherwise concatenation gives a five-step walk within that class. The same holds for the other endpoint.

There are no edges within a class since an edge can be padded to length five. Therefore projection is a homomorphism, preserving the line diameter bound and projecting the five-step walks between distinct classes. The diameter of $`H`$ is at most three. Adjacent classes have type three. If distinct classes $`A,C`$ both neighbor $`B`$, choose representatives $`a,c`$ joined respectively to $`b,b'\in B`$. No three-step walk can join $`a,c`$ since it would give a five-step walk from $`b`$ to $`b'`$. Hence $`A,C`$ have type two, ruling out triangles in $`H`$. In a 5-cycle of classes, take an edge between representatives of two consecutive classes. Each end belongs to a class two steps from the opposite class on that cycle. Thus both ends belong to the two-step set of any representative of the opposite class. This contradicts independence.

**Excluding a square.** Suppose $`A,B,C,D`$ in that order form a 4-cycle in $`H`$. In $`H`$ take five-step walks

```math
 A\,p\,q\,r\,s\,C,\qquad B\,u\,v\,w\,t\,D .
```

The edges $`qr,vw`$ force a common neighbor between some pair of their endpoints. Reversing the walks and relabeling the square if necessary, let $`h`$ be a common neighbor of $`q,v`$. Compare the edges $`DA,hv`$. The pairs $`D,v`$ and $`A,v`$ have three-step walks through $`t,w`$ and $`B,u`$ respectively. Also $`A,h`$ have a three-step walk through $`p,q`$. Thus only $`D,h`$ can have a common neighbor. Similarly for $`BC,qh`$, the pairs $`B,q`$, $`C,q`$ and $`B,h`$ have three-step walks through $`A,p`$, $`s,r`$ and $`u,v`$ respectively. Therefore $`C,h`$ have a common neighbor as well. The two-step set of $`h`$ contains the edge $`CD`$, impossible. The proof uses walks, so it does not require the displayed internal vertices to be disjoint.

**Lifting.** For any two-edge path $`ABC`$ with distinct ends, the corresponding type is two. Every two-step walk upstairs between the prescribed endpoints must project through $`B`$, since there are no 4-cycles in $`H`$. This proves property 2. A two-edge path with distinct ends in $`H`$ closes with a five-step walk to give a 7-cycle since no shorter closed odd walk exists. If $`H`$ has at least three vertices it follows that every edge is on a 7-cycle, so every base edge can be extended to such a two-edge path in either direction. This proves property 1. For a single base edge it follows from the absence of isolates. The bipartite assertion follows also by taking the two sides, since all opposite-side pairs are at distance one or three.

Finally any homomorphism to a graph of odd girth at least seven must separate vertices in different classes because of their five-step walk. This proves property 3, including the assertion about endomorphisms by applying the same argument to $`H`$. The regular case now follows from the [girth-six theorem](GIRTH-SIX.md) and the cycle case, since a nonbipartite quotient has a 7-cycle.

## The degree-two case

Assume the quotient is nonbipartite and has a vertex $`v`$ of degree two, with neighbors $`u,w`$. Put $`A=N(u)\setminus\{v\}`$ and $`B=N(w)\setminus\{v\}`$ in $`H`$. These are nonempty and disjoint, and $`A\cup B\cup\{v\}`$ is independent.

Every vertex of the third layer from $`v`$ has a neighbor in $`A`$ or $`B`$ and at most one in each by girth. Divide this layer into $`Y,Z,F`$ according as the vertex has a neighbor only in $`A`$, only in $`B`$, or in both. Here “only” refers to the two sets, allowing other neighbors within the layer. Every edge in this layer has one end in $`Y`$ and one in $`Z`$. Indeed by comparing with $`vu,vw`$ at least one end must have a neighbor in each of $`A,B`$. They cannot both have neighbors in the same one of those sets since the two-step sets of $`u,w`$ are independent. In particular each member of $`F`$ has degree two. Each $`a\in A`$ has a neighbor in $`Y`$, since the path $`vua`$ lies on a 7-cycle. The other arc from $`v`$ to $`a`$ starts through $`w,B`$ and must use an edge of the third layer. Likewise each $`b\in B`$ has a neighbor in $`Z`$.

In fact each $`a\in A`$ has just **one** neighbor in $`Y`$. Delete $`v`$ and $`F`$ temporarily. The graph that remains has sides

```math
 \{u\}\cup Y\cup B,\qquad \{w\}\cup Z\cup A .
```

Suppose there are two neighbors $`y,y'`$ of $`a`$ in $`Y`$. They must have a five-step walk between them, necessarily a simple path since they have a common neighbor and there are no short odd closed walks. It must use a deleted vertex, and it cannot use two since each passage uses two edges to change sides, leaving one further change of sides if both are used. Passage through $`v`$ requires getting to $`u`$ in at least two steps and to $`w`$ from the other end in at least three. For passage through some $`f\in F`$, we need a single step from one end to the $`A`$-neighbor of $`f`$ and two steps from the other end to its $`B`$-neighbor. The former neighbor must be $`a`$, producing a 5-cycle through $`a,f`$ and the other end. This proves uniqueness. By symmetry the same holds for $`B,Z`$. Denote the paired vertices by $`a,y_a`$ and $`b,z_b`$.

For each $`(a,b)\in A\times B`$ exactly one of the following holds.

* The pair shares a neighbor $`f_{ab}\in F`$.
* The vertices $`y_a,z_b`$ are adjacent.

Indeed these are the only ways to join $`a,b`$ in two or three steps and both cannot hold by girth. Distinct pairs of the first kind must agree in at least one coordinate, since otherwise their $`F`$-vertices would have distance four. Thus, after possibly interchanging sides, all pairs of the first kind have the same first coordinate.

If there are no such pairs, every member of $`Y`$ is joined to every member of $`Z`$. Neither set can have two vertices, since the five-step path argument above would require a member of $`F`$ to join two vertices of $`Y`$ or two of $`Z`$. This gives $`C_7`$.

Otherwise let the common first coordinate be $`a_0`$. The graph between $`Y`$ and $`Z`$ has no isolated vertices since every vertex in $`H`$ has degree at least two. Thus $`|B|\ge2`$, and some $`a_1\ne a_0`$ exists. All rows other than $`a_0`$ have every possible adjacency, so by girth there is exactly one such row and $`y_{a_0}`$ has exactly one neighbor $`z_{b_0}`$. If there were two other columns $`b_1,b_2`$, then the edges $`a_0 f_{a_0 b_1}`$ and $`y_{a_1} z_{b_2}`$ would have no pair of endpoints with a common neighbor. Therefore $`|A|=|B|=2`$. The cycle

```math
 u,v,w,b_0,z_{b_0},y_{a_0},a_0,f_{a_0b_1},b_1,z_{b_1},y_{a_1},a_1,u
```

has the three further edges $`ua_0,wb_1,z_{b_0}y_{a_1}`$, as claimed.

## Scope and checks

This is a partial structural result toward [Kumar, Mohar and Pragada, Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4). The quotient has a girth restriction stronger than that on the original graph. Counting only its edges does not bound the edges between its fibers. Graphs with 5-cycles, including the truncated Witt graph, are outside this reduction.

The [earlier source screen](SOURCES.md) was extended on 12 December 2026 with searches for odd girth seven with line diameter three, homomorphisms to the odd graph and equivalence by walks of length five. I did not locate this reduction in that bounded search. No independent mathematical review or Lean verification is claimed.

Run `python3 research/erdos-934-line-diameter/check_odd_quotient.py` from the repository root. The script checks the relation, local surjectivity, all prescribed two-step lifts, and the quotient on the three displayed nonbipartite examples and their twin expansions. It also checks planes of orders two and three, one split of each and products of $`O_4`$ with their symmetric incidence relations. The truncated Witt graph and the folded 7-cube test the two main hypotheses separately. These finite checks are illustrative.
