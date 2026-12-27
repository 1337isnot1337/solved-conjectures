# Large sets of movable positions force cliques

This structural reduction for [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5) on [issue #842](https://github.com/1337isnot1337/solved-conjectures/issues/842) uses the [hole argument](hole.md) and [projection proof](projection.md). Neither matching support nor circuit elimination is assumed.

Fix an even $k\ge 2$ and a rank bound $r\ge 2$. A *type* is a family of sets of sizes from $2$ to $r$ such that no two meet in just one point. Suppose a union of $k$ types has no weak proper vertex $k$-coloring. Take a counterexample on the fewest vertices. Keep just the inclusion-minimal edges, each assigned to one type. Among such examples on this many vertices maximize the counts of edges of sizes $2,3,\ldots,r$ in lexicographic order. Write $G$ for the graph of its two-element edges, called pairs.

**Reduction.** The following hold in this example.

1. Each vertex belongs to at most $`(r-1)^{r-1}`$ edges of any given type, and has pair degree at most $k$.
2. Suppose $U$ has $m\ge r+1$ vertices. Put a hole at one vertex of $U$ and distinct tokens on the others. Suppose slides along pairs in $U$ can reach every arrangement of these tokens and the hole. Then $U$ is a clique of $G$.
3. In particular every $U$ with $m\ge\max(10,r+1)$ vertices and minimum internal pair degree at least $9m/10$ is a clique. Every maximal clique of size at least $r+1$ has size at most $k$ and each vertex outside it has at most one neighbor in it. Distinct maximal cliques of size at least $r+1$ meet in at most one vertex, and any two whose sizes sum to more than $k+2$ are disjoint (in particular, all such maximal cliques of size greater than $(k+2)/2$ are pairwise disjoint).

The last assertions concern maximal cliques of size at least $r+1$. The reduction alone does not rule out a counterexample.

## Branching inside a type

Any proper subset $S$ of an edge $E$ of type $t$, with $|S|\ge 2$, meets some edge of $t$ in exactly one point. Otherwise insert $S$ in $t$ and discard all supersets throughout the hypergraph. There was no old edge contained in $S$, so this increases the lexicographic vector. Every coloring of the new instance would color the old instance.

Start with $`S=\{v\}`$. If there are no edges of $t$ through $v$, there is nothing to count. Otherwise at each node of a tree keep a subset $S$ lying in some edge of $t$. Stop when $S$ is an edge. At any other node choose a witness $F$ in $t$ meeting $S$ in one point, using any incident edge for the root. Every edge of $t$ containing $S$ meets $F\setminus S$. Make children by adding a single point of $F\setminus S$ and retaining only subsets of edges. Every edge through $v$ appears at a leaf, the branching is at most $r-1$ and the depth at most $r-1$. This proves the bound. Pair edges of a type are a matching.

## Sliding and the labels on missing pairs

By vertex minimality, a proper coloring with just one uncolored vertex (the hole) exists for each hole position. Each of the $k$ colors is blocked there by an edge whose other vertices have that color. Different colors' blockers meet just at the hole. Each color therefore uses just one type and the $k$ types occur bijectively.

A slide of the hole along a pair preserves propriety. The neighbor's color is blocked by that pair, so every blocker for that color is in its type and contains the neighbor. Use the assumed slides within $U$, leaving everything else fixed. The $m-1$ movable colors must be distinct since two equal tokens could be placed on a pair. Denote their set by $J$.

For a fixed hole $x$ in $U$, the colors outside $J$ have fixed blocking types. Indeed their color classes never move. For $`y\in U\setminus\{x\}`$ and $j\in J$, put color $j$ at $y$. Every blocker of $j$ at $x$ contains $y$, since otherwise it would still block with $x$ given color $j$ and the hole at $y$. These blockers meet $U$ in exactly $`\{x,y\}`$ and are determined by $x,y,j$ and the exterior coloring. Denote their type by $b_{xy}(j)$.

In the square array at $x$ with rows $y$, columns $j$ and these types as entries, every permutation transversal uses each of the same $m-1$ types once. Each symbol occurs $m-1$ times by counting transversals, and two occurrences share a row or a column. Thus each symbol fills a whole row or a whole column. There is a constant row from any pair at $x$, and such a pair exists by the slide hypothesis. Hence all rows are constant.

For any missing pair $xy$ we now have, in one type $t$, an edge through $x,y$ for **each** of the $m-1$ colors, with nonempty, pairwise disjoint exterior parts. An edge in $t$ containing $x$ but not $y$ would have to meet every one of these exterior parts. Its size would be at least $m>r$. The same applies with the endpoints exchanged. So $xy$ could be inserted in $t$, contrary to maximality of the pair count. This proves the second assertion.

## Two consequences

If the minimum degree inside $U$ is at least $9m/10$ and $m\ge 10$, fix any root $x$ for the hole. For each pair $uv$ away from $x$, choose a common neighbor of $x,u,v$, possible by the degree bound. Slide to it, go around its triangle with $u,v$ and slide back. This transposes the tokens at $u,v$. Since deleting $x$ leaves a connected graph, these transpositions generate every permutation with hole at $x$. The hole itself can reach every position.

If an exterior vertex $w$ has two neighbors $x,y$ in a clique of size at least $r+1$, take $x$ as root. Triangle moves transpose $w$ with $y$ and permute all clique positions other than the root. Thus the enlarged set is again a clique. This proves the claimed neighbor bound for a maximal clique. Consequently any two distinct maximal cliques $A,B$ of size at least $r+1$ meet in at most one vertex, since any point of $`B\setminus A`$ has at most one neighbor in $A$. If they share a vertex $v$, its pair neighbors in $`A\setminus\{v\}`$ and $`B\setminus\{v\}`$ are disjoint, so $`\deg_G(v)\ge |A|+|B|-2`$. Since $`\Delta(G)\le k`$, such cliques are disjoint whenever $`|A|+|B|>k+2`$. Finally maximum degree bounds clique size by $k+1$, and a clique of that size is impossible. Its $k$ matchings would contain at most $k^2/2$ pairs, fewer than required because $k$ is even.

These are written arguments; see the [linear-rank review](LINEAR-REVIEW.md) for the 27 December 2026 disjointness correction and review record.
