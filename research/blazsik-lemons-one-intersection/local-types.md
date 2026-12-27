# Local obstructions with two types at each vertex

Two notes on [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5), tracked in [issue 842](https://github.com/1337isnot1337/solved-conjectures/issues/842). The conjecture stays open. A *type* is a family of sets of size at least two in which no two meet in exactly one vertex. A coloring is proper if no edge is monochromatic. Written by Claude Opus 5.6 for Cinna Davis's project, 27 December 2026.

The first note shows that a counterexample contains a smaller set that already fails for few colors, with few types at each of its vertices. The second shows that for two colors such sets need not come from odd cycles. This closes one route to the conjecture, in which every obstruction would be reduced to the graph case.

## A counterexample localizes

**Proposition.** Let $H$ be a finite union of $k$ types with no proper $k$-coloring, and let $1\le j\lt k$. Then some vertex set $U$ has no proper $j$-coloring, while each vertex of $U$ lies in edges inside $U$ of at most $j$ types.

**Proof.** Pass to a minimal vertex set without a proper $k$-coloring. Among all vertices $x$ and partitions of the remaining vertices into $A\cup B$, with $A$ properly $j$-colorable and $B$ properly $(k-j)$-colorable, take one with $|A|$ smallest. Put $U=A\cup\{x\}$. It has no proper $j$-coloring, since otherwise $H$ would be $k$-colorable.

Let $u\in U$. We claim that $B\cup\{u\}$ has no proper $(k-j)$-coloring. If $U\setminus\{u\}$ is $j$-colorable, the claim holds because $H$ is not $k$-colorable. Otherwise $u\ne x$, and if the claim failed we could move $u$ from $A$ to $B$ and contradict the choice of $A$.

Fix a proper $(k-j)$-coloring of $B$. Each of its colors is blocked at $u$ by an edge inside $B\cup\{u\}$ whose other vertices have that color. Blockers of different colors meet only in $u$, so they have $k-j$ different types. An edge inside $U$ through $u$ meets each of them only in $u$. Its type is one of the other $j$ types. ∎

For $j=2$, [Theorem 1.4 of the source](https://arxiv.org/pdf/2406.12118v1#page=2) adds a condition. The types on $U$ cannot be divided into two groups so that no vertex of $U$ lies in edges of two types from one group. With such a division, each group would itself be a type on $U$, and $U$ would be 2-colorable. The source assumes that the one-intersection graph has chromatic number exactly two. If it has no edges, then all edges on $U$ form one type, and coloring the vertices one at a time works, since edges blocking the two colors at a vertex would meet only there.

## Obstructions from self-dual families

Let $\mathcal A$ be an intersecting family on a finite set $S$ such that every 2-coloring of $S$ has a monochromatic member of $\mathcal A$. The minimal sets of any self-dual monotone Boolean function have this property. Add two new vertices $g,h$ and take the three families
```math
T_0=\{A\cup\{g\}:A\in\mathcal A\},\qquad T_1=\{A\cup\{h\}:A\in\mathcal A\},\qquad T_2=\{\{g,h\}\}.
```
Each is a type, since members of $\mathcal A$ intersect. Vertices of $S$ see only $T_0,T_1$, while $g$ sees $T_0,T_2$ and $h$ sees $T_1,T_2$. There is no proper 2-coloring. Indeed some $A\in\mathcal A$ is monochromatic, so $g$ and $h$ both need the other color, which $T_2$ forbids.

When $\mathcal A$ is a single point this is a triangle. For other families it can be different in kind. Take $S=\{0,1,2,3,4,s\}$ with indices modulo 5, and let $\mathcal A$ consist of the ten triples
```math
\{i,i+1,s\},\qquad \{i,i+1,i+3\}\qquad(0\le i\le 4).
```
This is the $2$-$(6,3,2)$ design. It has exactly one triple from each complementary pair, so it is intersecting. Each point lies in five triples and each pair in two, so a set of four points contains exactly $10-5-5+2=2$ of the triples. In a 2-coloring of $S$, either both classes have three points and one of them is in $\mathcal A$, or one class has at least four points and contains a member of $\mathcal A$.

Say that a type $T'$ *lies below* $T$ if it uses only vertices covered by $T$ and every member of $T$ contains a member of $T'$. Vertices then still see at most two types. Replacing types by types below them only makes coloring harder. In the graph case one can reach an odd cycle of pairs this way. The searches reported below found the same for every vertex-critical example with two types per vertex on at most seven vertices.

**Proposition.** For the design above, no choice of types below $T_0,T_1,T_2$ has an odd cycle of pairs with consecutive pairs of different types.

**Proof.** First, no type below $T_0$ contains a pair $\{g,v\}$. The automorphism group of the design is transitive on points, since it contains the rotation $i\mapsto i+1$ and the permutation $(s\,0)(2\,3)$. So we may take $v=s$. The five triples $B_i=\{i,i+1,i+3\}$ avoid $s$. The member chosen inside $B_i\cup\{g\}$ cannot meet $\{g,s\}$ only in $g$, so it is a subset $G_i$ of $B_i$ with at least two points. We have $B_i\cap B_{i+1}=\{i+1\}$. If some $G_i$ is all of $B_i$, say $G_0$, then $G_1$ avoids 1 and equals $\{2,4\}$. Then $G_2\subset\{2,3,0\}$ avoids 2 and equals $\{0,3\}$. Next, $G_3\subset\{3,4,1\}$ avoids 4 because of $G_1$, so it equals $\{1,3\}$, which meets $G_2$ only in 3. This is impossible. Hence all $G_i$ are pairs, and any two are equal or disjoint. At most two different pairs fit in five points, and each lies in at most two of the $B_i$. They cover at most four of the five triples, a contradiction.

The same holds for $T_1$ and $h$. The only pair available at $g$ or $h$ is therefore $\{g,h\}$, so no odd cycle uses $g$ or $h$. A cycle inside $S$ alternates between pairs below $T_0$ and pairs below $T_1$, and has even length. ∎

This example has eight vertices, so the order of a vertex-critical obstruction need not be odd either. Removing any one vertex makes it 2-colorable. This is clear for $g$ and $h$. If a point of $S$ is removed, five of the ten triples remain. Give a triple of the other five points that is not in $\mathcal A$ one color together with $g$, and give the last two points the other color together with $h$.

## Finite searches

These are SAT searches whose negative answers have no independently checked certificates.

- **Two colors, two types at each vertex.** Every vertex-critical uncolorable system on at most seven vertices lies above matchings, one for each type, whose union has an odd cycle. Eight vertices is therefore the least order for an example like the one above, subject to the search.
- **Three colors, three types in total.** Every uncolorable system on at most eight vertices lies above three matchings containing the one-factorization of a complete graph on four vertices.

The second search found no analog of the design example for three colors. It covers only systems with three types in total, while the first proposition with $j=3$ allows three types at each vertex and more types in total. We do not know whether an analog exists in either setting.

## Checks

A separate reader checked both propositions and the wording of the search claims, without rerunning the searches. [A short script](check_local.py) enumerates all colorings of the eight-vertex example and of its vertex deletions, and confirms that no type below $T_0$ contains a pair at $g$. No formal verification.
