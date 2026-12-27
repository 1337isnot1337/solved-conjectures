# Optimal tree-decompositions for graphs of maximum degree four

Claude and Cinna Davis · 27 December 2026

Graphs are finite and simple. A *tree-decomposition* of a graph $`G`$ is a tree $`T`$ with a set $`B_x\subseteq V(G)`$, called a *bag*, for every node $`x`$ of $`T`$, such that every edge of $`G`$ has both ends in some bag, and for every vertex $`v`$ the set $`T(v)`$ of all nodes $`x`$ with $`v\in B_x`$ induces a nonempty subtree of $`T`$. Its *width* is the largest size of a bag minus one. It is *optimal* if its width is the treewidth $`\mathrm{tw}(G)`$. The treewidth of a set of vertices is the treewidth of the subgraph that it induces.

> **[Hendrey and Wood, Problem 1](https://arxiv.org/pdf/2511.22196#page=23).** Is there a constant $`c`$ such that every graph with maximum degree at most $`4`$ has an optimal tree-decomposition such that every bag has treewidth at most $`c`$?

**Theorem.** Yes, with $`c=4`$. This is best possible.

The constant cannot be smaller, because in every tree-decomposition of $`K_5`$ some bag contains all five vertices.

As in the paper of Hendrey and Wood, let $`n_i(D)`$ be the number of bags of size $`i`$ of a tree-decomposition $`D`$ of $`G`$. We call $`D`$ *basic* if the vector $`(n_{|V(G)|}(D),\dots,n_1(D))`$ is lexicographically minimal among all tree-decompositions of $`G`$. The lexicographic order on vectors of nonnegative integers of a fixed length is a well-order, so basic tree-decompositions exist. They are optimal, because an optimal tree-decomposition has $`n_i=0`$ for all $`i>\mathrm{tw}(G)+1`$. We prove the theorem for every basic tree-decomposition.

If $`D'`$ is obtained from $`D`$ by replacing one bag of size $`i`$ by any number of bags that are all smaller than $`i`$, or by deleting a vertex from one or more bags, then the vector of $`D'`$ is smaller. So this is impossible if $`D`$ is basic and $`D'`$ is a tree-decomposition of $`G`$. Bags may be empty.

## Two lemmas

Let $`(B_x)_{x\in V(T)}`$ be a basic tree-decomposition of a graph $`G`$. For an edge $`xy`$ of $`T`$ let $`V_{x,y}`$ be the union of all bags $`B_z`$ such that $`z`$ is in the component of $`T-xy`$ that contains $`x`$. So $`V_{x,y}\cup V_{y,x}=V(G)`$, and $`V_{x,y}\cap V_{y,x}=B_x\cap B_y`$, and there is no edge of $`G`$ between $`V_{x,y}\setminus B_y`$ and $`V_{y,x}\setminus B_x`$.

**Lemma 1.** Let $`xy`$ be an edge of $`T`$ and let $`u\in B_x\cap B_y`$. Then $`u`$ has a neighbour in $`V_{x,y}\setminus B_y`$ and a neighbour in $`V_{y,x}\setminus B_x`$.

*Proof.* By symmetry it is enough to consider the second claim. Suppose that $`u`$ has no neighbour in $`V_{y,x}\setminus B_x`$. Delete $`u`$ from all bags $`B_z`$ such that $`z`$ is in the component of $`T-xy`$ that contains $`y`$. The nodes whose bags still contain $`u`$ induce a subtree that contains $`x`$. Let $`w`$ be a neighbour of $`u`$. Then $`w\in V_{x,y}`$. If $`w\in B_x`$, then $`u`$ and $`w`$ are both in $`B_x`$. If $`w\notin B_x`$, then $`w\notin V_{y,x}`$, so the bag that contained $`u`$ and $`w`$ has not changed. So we have a tree-decomposition of $`G`$, and at least the bag $`B_y`$ is smaller than before. This contradicts the choice of the tree-decomposition. ∎

**Lemma 2.** Let $`x`$ be a node of $`T`$ and let $`u\in B_x`$. Let $`J`$ be the set of all neighbours $`y`$ of $`x`$ in $`T`$ with $`u\in B_y`$. Then

```math
B_x=\{u\}\cup(N(u)\cap B_x)\cup\bigcup_{y\in J}(B_x\cap B_y).
```

*Proof.* Let $`Z`$ be the right-hand side. Clearly $`Z\subseteq B_x`$. Change the tree-decomposition as follows. Replace the bag $`B_x`$ by $`B_x\setminus\{u\}`$. Add a new node $`z`$ with the bag $`Z`$ and the edge $`xz`$. For every $`y\in J`$ replace the edge $`xy`$ by $`zy`$.

The result is a tree-decomposition of $`G`$. To see this, first consider $`u`$. In the old tree, the neighbours of $`x`$ in $`T(u)`$ are exactly the nodes in $`J`$. They are now adjacent to $`z`$. So the new set of nodes for $`u`$ is $`(T(u)\setminus\{x\})\cup\{z\}`$, which induces a subtree. Now let $`w\ne u`$. If $`w\notin B_x`$, then $`T(w)`$ is contained in one component of $`T-x`$, and nothing changes. If $`w\in B_x`$, then the new set is $`T(w)`$ or $`T(w)\cup\{z\}`$. For every $`y\in J`$ with $`w\in B_y`$ we have $`w\in Z`$, so $`y`$ is adjacent to the node $`z`$ of this set, which is adjacent to $`x`$. All other neighbours of $`x`$ are still adjacent to $`x`$. So the set induces a subtree. An edge $`uw`$ with $`w\in B_x`$ has both ends in $`Z`$. For all other edges with both ends in $`B_x`$ the ends are in $`B_x\setminus\{u\}`$.

If $`Z\ne B_x`$, then a bag of size $`|B_x|`$ has been replaced by two smaller bags, a contradiction. ∎

Lemma 2 says that two vertices of a bag that are not adjacent have a common adhesion set $`B_x\cap B_y`$. For the bags of clique trees of minimal triangulations this is a known property of potential maximal cliques, due to Bouchitté and Todinca (SIAM Journal on Computing 31, 2001).

## Proof of the theorem

Let $`G`$ have maximum degree at most $`4`$, let $`(B_x)_{x\in V(T)}`$ be a basic tree-decomposition of $`G`$, and let $`X=B_x`$ be a bag. We show that $`\mathrm{tw}(G[X])\le4`$. This is clear if $`|X|\le5`$. It is also clear if $`G[X]`$ has maximum degree at most $`2`$, because then its components are paths and cycles.

So let $`|X|\ge6`$ and let $`u\in X`$ have at least three neighbours in $`X`$. Let $`J`$ be as in Lemma 2. By Lemma 1, for each $`y\in J`$ the vertex $`u`$ has a neighbour in $`V_{y,x}\setminus X`$. These sets are disjoint for different $`y`$, and they are disjoint from $`X`$. So $`|J|\le4-3=1`$. If $`J=\emptyset`$, then Lemma 2 gives $`X=\{u\}\cup(N(u)\cap X)`$ and $`|X|\le5`$, a contradiction. So $`J=\{y\}`$ for some $`y`$. In particular $`u`$ has a neighbour outside $`X`$, so it has exactly three neighbours in $`X`$. This holds for every vertex $`u\in X`$ with at least three neighbours in $`X`$. So $`G[X]`$ has maximum degree at most $`3`$.

Fix such a vertex $`u`$ and the node $`y`$. Let $`S=X\cap B_y`$ and $`R=X\setminus S`$. By Lemma 2 every vertex of $`R`$ is a neighbour of $`u`$, so $`|R|\le3`$. By Lemma 1 every vertex of $`S`$ has at least one neighbour in $`V_{x,y}\setminus B_y`$ and at least one in $`V_{y,x}\setminus X`$. Both sets are disjoint from $`S`$. So every vertex of $`S`$ has at most two neighbours in $`S`$. So the components of $`G[S]`$ are paths and cycles, and $`\mathrm{tw}(G[S])\le2`$.

Adding one vertex to a graph increases the treewidth by at most one. So if $`|R|\le2`$, then $`\mathrm{tw}(G[X])\le4`$.

Let $`|R|=3`$. Then $`R`$ is the set of all neighbours of $`u`$ in $`X`$, and $`u`$ has no neighbour in $`S`$. Let $`a\in R`$. The vertex $`a`$ has at most three neighbours in $`X`$, and one of them is $`u`$. So $`a`$ has at most two neighbours in $`S\setminus\{u\}`$. In the graph $`G[S\cup\{a\}]`$ the vertex $`u`$ has degree one. After deleting it, only the at most two neighbours of $`a`$ in $`S\setminus\{u\}`$ can have degree three, and all other vertices have degree at most two. A graph with a $`K_4`$ minor contains a subdivision of $`K_4`$, so it has at least four vertices of degree at least three. So $`G[S\cup\{a\}]`$ has no $`K_4`$ minor, and its treewidth is at most $`2`$. Adding the other two vertices of $`R`$ gives $`\mathrm{tw}(G[X])\le4`$. ∎

## Remarks

1. If $`G`$ has maximum degree $`\Delta`$, then Lemma 1 shows that in a basic tree-decomposition every set $`B_x\cap B_y`$ with $`xy\in E(T)`$ induces a subgraph of maximum degree at most $`\Delta-2`$.
2. Liu, Norin and Wood proved that graphs of maximum degree at most $`5`$ have tree-decompositions with bags of bounded treewidth, without a condition on the width. We do not know whether optimal ones exist for maximum degree $`5`$.
