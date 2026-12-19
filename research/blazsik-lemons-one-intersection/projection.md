# Eliminating a complete graph minus a matching

This is a partial reduction for [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5) on [issue #842](https://github.com/1337isnot1337/solved-conjectures/issues/842). A type is a family of edges in which no two meet in exactly one vertex. All hyperedges have size at least two. The pair graph consists of the hyperedges of size exactly two.

**Theorem.** Fix an even integer $k\ge 6$. In a hypergraph which is a union of $k$ types, suppose some $k$ vertices induce a pair graph missing at most a matching from the complete graph. One can delete all $k$ vertices, adding constraints to the same $k$ types on the remaining vertices, so that **every** proper weak $k$-coloring of the resulting hypergraph extends to the original hypergraph.

In particular a minimum-order counterexample to the conjecture cannot contain such a set. Indeed, a counterexample to the coloring conclusion with at most $k$ types must have one-intersection chromatic number exactly $k$. With fewer types the greedy algorithm works, since edges through an uncolored vertex forbidding distinct colors meet just there. We may assign each original edge to a single type even when a cover offers a choice.

## Projecting constraints in pairs

Delete a set $U$ of vertices. For each type $t$ choose a matching on $U$, possibly empty. Retain all edges outside $U$. For each matched pair $x,y$ for $t$, take all choices of two type-$`t`$ edges meeting $U$ in $`\{x\}`$ and $`\{y\}`$, respectively. Write $A,B$ for their nonempty parts outside $U$. Add the edge $A\cup B$ to type $t$. There is no restriction on reusing vertices of $U$ in the matchings for different types.

Two outside parts from the same vertex intersect, since otherwise the original edges meet exactly in that vertex. Two from different vertices never intersect in exactly one point. In particular $A\cup B$ has size at least two. An old exterior edge cannot meet this union in just one point, for it would meet one of the original edges that way. Unions from disjoint matched pairs cannot meet in just one point either, by the different-vertex observation. For two unions $A\cup B$ and $A'\cup B'$ from the same pair, a unique common point would have to lie in both $A\cap A'$ and $B\cap B'$. Then $A\cap B'$ would consist of just that point. This proves that the new families are types.

After properly coloring the outside, say that $t$ forbids a color at $x$ from outside if a type-$`t`$ edge meeting $U$ only at $x$ has all its other vertices in that color. **No matched pair for $t$ has the same color forbidden from outside by $t$ at both ends.**

## Choice of the matchings

Now take $U$ as in the theorem. The actual pairs in $U$ belonging to type $t$ form a matching. Let $X_t$ be the vertices of $U$ left uncovered by these pairs. Its size is even. In the projection for $t$, match the ends of every missing pair of the pair graph inside $X_t$, then pair the rest of $X_t$ arbitrarily. The first step is possible since the missing pairs are disjoint. This construction uses no information from a coloring.

Fix a proper coloring of the projected hypergraph and suppose it cannot extend. We derive a contradiction.

## Moving the uncolored vertex

Color all but one vertex of $U$ greedily, keeping a neighbor in the pair graph uncolored at every step. This is possible by ordering a spanning tree from leaves to root. At a step with an uncolored neighbor, the type of that pair cannot forbid a color, since any edge of that type through the current vertex must contain the neighbor. There are at most $k-1$ other types.

Call the remaining uncolored vertex the hole. At a hole, all $k$ colors must be forbidden. An edge through the hole whose remaining vertices all have color $j$ is a blocker for $j$. Blockers for distinct colors meet just at the hole. Thus each color has a unique blocking type, and the $k$ types occur bijectively. Along any actual pair from the hole to a colored neighbor we can exchange the hole and that color. All blockers for that color have the type of the pair and must contain the neighbor. Hence every such move preserves propriety. This uses only the pair case of the [one-hole argument](hole.md) and requires no saturation.

These moves realize all permutations of the colored positions with the hole fixed at any chosen $x$. For an actual pair $u,v$ away from $x$, if $x$ is adjacent to both, move the hole around the triangle to transpose their colors. Otherwise one of $u,v$ is the unique nonneighbor of $x$. Among the at least three other positions outside $`\{x,u,v\}`$, at most one fails to be adjacent to all three. Move the hole to a common neighbor, perform the triangle transposition and return. Since the pair graph minus $x$ is connected, such transpositions generate all permutations. The hole itself can travel anywhere by connectedness.

In particular the $k-1$ colors on the colored positions of $U$ are distinct, since two equal colors could be moved onto an actual pair. Denote their set by $J$ and the remaining color by $c$. At each $x$ with the hole there, color $c$ is blocked from outside by a type $a_x$, independent of the arrangement. No color in $J$ is blocked from outside at $x$, since each can occupy $x$ in some proper partial coloring.

## Completing the pair labels

For $x\ne y$ in $U$ and $j\in J$, put the hole at $x$ and put $j$ at $y$. Every blocker for $j$ must contain $y$, and its only vertices in $U$ are $x,y$. The type $b_{xy}(j)$ is determined by the two positions, $j$ and the fixed outside coloring. Thus $b_{xy}(j)=b_{yx}(j)$. For an actual pair this is its original type, for every $j$.

For fixed $x$, the actual neighbors use their distinct original types, and $a_x$ is already taken. There is at most one other position $y$. If present it must use the sole remaining type, regardless of $j$. Thus the labels give a proper edge coloring of the complete graph on $U$ by the $k$ types, with exactly $a_x$ missing at $x$.

For any $t$, the edges added to this complete graph with label $t$ are missing pairs with both endpoints in $X_t$. Our projection matching for $t$ contains every one of these pairs. Removing their endpoints from $X_t$ therefore leaves a union of whole matched pairs. The vertices left are precisely those with $a_x=t$. At least one such vertex exists for some $t$. Its matched partner has the same missing type and both have the same color $c$ forbidden from outside by that type. This contradicts the projection property, proving the theorem.

## Scope

The proof also applies when some more edges are missing provided the pair graph has the stated permutation property, the missing labels are independent of the positioned color, and the possible added pairs on each $X_t$ can all be included in a matching fixed before coloring the outside. The argument above proves these conditions for a deleted matching. It gives no reason for an arbitrary hypergraph to contain such a set. The full even-color statement remains open here.
