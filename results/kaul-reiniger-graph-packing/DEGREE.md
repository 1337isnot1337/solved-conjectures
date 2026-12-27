# Extremal pairs in the degree-sum packing theorem

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`G,H`$ be simple graphs on $`n`$ vertices each. They pack if there is a bijection taking edges to nonedges. Write $`b=\Delta(G)`$ and let $`d`$ be any nonnegative integer such that $`H`$ is $`d`$-degenerate. This means every nonempty subgraph of $`H`$ has a vertex of degree at most $`d`$. Let $`S_j(F)`$ denote the sum of the $`j`$ largest degrees in $`F`$, padding with zeros if necessary.

[Kaul and Reiniger, Theorem 5](https://arxiv.org/pdf/2111.12762v1#page=3) prove packing under $`S_b(H)+S_d(G)\lt n`$. We answer [their Question 6](https://arxiv.org/pdf/2111.12762v1#page=3) about equality. The main step is a permutation argument. A vertex on a single conflicting edge can be exchanged with every label on a certain set of positions, while keeping just one conflict. This makes each permutation of the labels on those positions available. Comparing the covers by neighborhoods before and after reversing the conflicting edge rules out the entire case $`b,d\ge2`$.

## Classification

**Theorem.** Suppose $`S_b(H)+S_d(G)\le n`$. The graphs pack except in the following cases, all at equality.

* **A matching on the $`G`$ side.** Here $`b=1`$, $`G`$ is a perfect matching, $`1\le d\le n/2`$ and $`\Delta(H)=n-d`$. At least one of the following holds.
  * $`H`$ contains the complete bipartite graph $`K_{d,n-d}`$ and both parts have odd order.
  * $`H`$ contains a clique on $`d`$ vertices with at least $`n-2d+1`$ common neighbors.
* **A forest on the $`H`$ side, with $`b\ge2`$.** Here $`d=1`$, and either of the following holds.
  * $`H`$ is a perfect matching, $`n=2b`$, and $`G`$ contains a clique of order $`b+1`$ or is $`K_{b,b}`$ with $`b`$ odd.
  * $`G`$ is a disjoint union of at least two cliques of order $`b+1`$, and $`H`$ is a star with $`n-2b+1`$ leaves together with $`b-1`$ disjoint single edges.

The containment conditions allow extra edges consistent with the hypotheses. For instance the common-neighbor example includes the join of a $`d`$-clique and an independent set of order $`n-2d+1`$, together with $`d-1`$ isolated vertices. Its degeneracy is $`d`$ and its maximum degree is $`n-d`$. For $`2\le d\lt n/2`$ this supplies an obstruction beyond the examples in the question. There is also a missing family when $`H`$ is a forest.

## Support and the matching case

We may assume both graphs have edges. Suppose they fail to pack. More than $`S_d(G)`$ vertices are nonisolated in $`G`$. Otherwise place those vertices one at a time into $`H`$. At most $`S_b(H)`$ positions are forbidden by the neighbors already placed, and fewer than $`S_d(G)`$ are occupied. Assign the isolates last. Similarly $`H`$ has more than $`S_b(H)`$ nonisolated vertices, using a degeneracy order with at most $`d`$ earlier neighbors. In particular $`G`$ has more than $`d`$ nonisolated vertices and $`H`$ more than $`b`$, since the sum of the largest $`j`$ degrees is at least the support size if that size is at most $`j`$.

If $`b=1`$, say $`G`$ has $`m`$ edges. We have $`S_d(G)=d`$, and the complement of $`H`$ has no matching of size $`m`$. By the [Tutte–Berge formula](https://www.cs.mcgill.ca/~ytamit/files/proof-tutte-berge.pdf#page=1) there is a set of $`s`$ vertices whose deletion from this complement leaves at least $`s+n-2m+2`$ odd components. Let the sizes of **all** remaining components be $`x_1\le\cdots\le x_k`$. Thus $`k\ge s+n-2m+2\ge2`$. All edges between different components belong to $`H`$. Consequently
```math
 \Delta(H)\ge n-s-x_1,\qquad d\ge n-s-x_k.
```
The latter follows by taking the minimum degree of the induced graph on these $`n-s`$ vertices. Now
```math
 n\ge\Delta(H)+d\ge n-s+\sum_{i=2}^{k-1}x_i
 \ge n-s+k-2\ge n+(n-2m)\ge n .
```
Thus $`G`$ is a perfect matching, $`\Delta(H)=n-d`$, $`k=s+2`$, all components are odd and the intermediate sizes are one. If $`s=0`$, we obtain the first containment with part sizes $`d`$ and $`n-d`$. Otherwise all but the largest part are singletons. There are $`d=s+1`$ such parts apart from the chosen largest part. They form a clique complete to the $`n-2d+1`$ vertices of that part. Also $`d\le n/2`$ since the displayed degree bounds are equalities and $`x_1\le x_k`$.

Conversely, a perfect matching cannot fit in the complement in the first case, since it cannot cross between the two odd parts. In the second case all $`d`$ clique vertices would need mates among at most $`d-1`$ vertices. This proves the matching clause.

The case $`b\ge2,d=1`$ is exactly the [forest classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/FOREST.md). It remains to exclude $`b,d\ge2`$.

## All the transpositions at equality

Assume $`b,d\ge2`$. Delete edges of $`H`$ until it is minimal subject to nonpacking. The hypothesis and the support conclusions still hold, with the same $`d`$, and we keep the notation $`H`$ for the smaller graph.

Choose $`u`$ of minimum positive degree in $`H`$, so $`r=d_H(u)\le d`$ by degeneracy on the nonisolated vertices. Write $`A=N_H(u)`$. Pack after deleting any edge $`uv`$ incident with $`u`$. Upon restoring it we have a bijection $`f`$ from labels in $`H`$ to positions in $`G`$ with sole conflict $`uv`$. In what follows a **state** is any such bijection with sole conflict between $`u`$ and some member $`v`$ of $`A`$.

For a state put
```math
 B=\bigcup_{a\in A}N_G(f(a)),\qquad
 T=f^{-1}(N_G(f(u))),\qquad C=\bigcup_{t\in T}N_H(t).
```
Here $`B`$ is a set of positions and $`T,C`$ are sets of labels. If a label $`x`$ other than $`u,v`$ belongs to neither $`f^{-1}(B)`$ nor $`C`$, interchanging $`u,x`$ removes every conflict. No edge between $`u`$ and $`x`$ could turn into a conflict as it would occupy the same unordered pair of positions. Also $`f(u)\in B`$ and $`u\in C`$. Counting $`u`$ twice and all labels other than $`u,v`$ at least once gives
```math
 n\le\sum_{a\in A}d_G(f(a))+\sum_{t\in T}d_H(t)
 \le S_r(G)+S_b(H)\le S_d(G)+S_b(H)\le n .
 \tag{1}
```
All inequalities are equalities. The support conclusions force $`r=d`$ and $`|T|=b`$. The two sums attain their respective maxima, and every $`f(a)`$ and every $`t\in T`$ is nonisolated in its graph. All positive degrees in $`H`$ are at least $`d`$. The neighborhoods forming $`B`$ are pairwise disjoint, as are those forming $`C`$. Moreover
```math
 C=(V(H)\setminus(f^{-1}(B)\cup\{v\}))\cup\{u\},\qquad f(v)\notin B.
 \tag{2}
```

Two operations preserve the state condition.

1. Reverse the conflict by interchanging $`u,v`$. The same edge is the sole conflict by (2), since $`v\notin C`$ and $`f(v)\notin B`$.
2. For any $`y\in B`$ interchange $`u`$ with the label $`x`$ there. The case $`x=u`$ does nothing. Otherwise $`x\notin C`$ and $`x\ne v`$, so the label moved into $`f(u)`$ creates no conflict. The position $`y`$ is adjacent to the image of a unique $`a\in A`$. This $`a`$ is distinct from $`x`$ since $`G`$ has no loops. The edge $`ua`$ becomes the sole conflict. Even if $`x\in A`$, the edge $`ux`$ stays on its old pair of positions and does not conflict.

For each $`a\in A`$ there is a position adjacent to $`f(a)`$, as its degree is positive. Use the second operation there to make $`ua`$ the conflict, then reverse it. Since $`u`$ always occupies a position of degree $`b`$ by (1), every $`f(a)`$ has degree $`b`$.

Now $`f(A)`$ is independent in $`G`$. Indeed, each position has at most one neighbor in $`f(A)`$ by disjointness in $`B`$. If $`f(a)`$ had such a neighbor, choose another neighbor $`y`$ of $`f(a)`$, possible since $`b\ge2`$. Then $`y\notin f(A)`$, and moving $`u`$ to $`y`$ leaves $`f(A)`$ unchanged. But the new conflict is $`ua`$, and (2) would require $`f(a)\notin B`$. This is a contradiction.

Consequently $`|B|=db`$, and moving $`u`$ to any position in $`B`$ fixes the images of $`A`$. The positions $`B`$ stay unchanged. Such transpositions generate all permutations of the labels there, since each transposition of two labels different from $`u`$ is a product of three transpositions with $`u`$. Put
```math
 Z=f^{-1}(B)\setminus\{u\},\qquad |Z|=db-1 .
```
Every permutation of $`Z\cup\{u\}`$ on $`B`$ gives a state with the labels outside fixed. For every such state (2) says that $`C`$ avoids $`Z`$, so no member of $`T`$ has an $`H`$-neighbor in $`Z`$. In particular $`H`$ has no edge between $`A`$ and $`Z`$, since each $`a\in A`$ can be the conflicting neighbor.

## Reversing a freely chosen conflict

Fix $`a\in A`$ and put $`D=N_G(f(a))\subseteq B`$. Place $`u`$ at any $`p\in D`$. Reverse the resulting conflict $`ua`$. In the reversed state the set $`T`$ is exactly
```math
 \{a\}\cup R,\qquad R=\{\text{labels formerly in }D\setminus\{p\}\}.
```
Here $`R`$ can be any $`(b-1)`$-subset of $`Z`$. By (1) the neighborhoods in $`H`$ of its members are pairwise disjoint and every member is nonisolated. In particular when $`b\ge3`$ any two distinct labels in $`Z`$ have disjoint nonempty neighborhoods.

We first show that $`G[B]`$ has no edge. Otherwise place $`u`$ at an endpoint $`p`$ of such an edge, before reversal. Its $`T`$ contains a nonempty set of labels from $`Z`$, one per neighbor of $`p`$ inside $`B`$. Their number is at most $`b-1`$ since $`p`$ has a neighbor in $`f(A)`$, and $`b-1\lt |Z|`$. Keeping $`p`$ fixed, exchange any of these labels with one of $`Z`$ outside $`T`$. The union $`C`$ is unchanged by (2), and its covering neighborhoods are disjoint. Canceling the common neighborhoods shows that the exchanged labels have identical $`H`$-neighborhoods. By arbitrary permutation, every label in $`Z`$ has the same neighborhood $`M`$. This contradicts disjointness for $`b\ge3`$.

If $`b=2`$, put $`h=|M|`$. We have $`h\ge d`$ by nonisolation in the reversed states. The sets $`M,Z`$ are disjoint since a vertex cannot belong to its own neighborhood. They give a complete bipartite subgraph of $`H`$ with part sizes $`h`$ and $`2d-1`$. Degeneracy forces $`h=d`$, since $`2d-1>d`$. But the at least two vertices of $`M`$ have degree at least $`2d-1>d`$, so a member of $`Z`$ cannot occur in a maximizing set $`T`$ of two degrees. This contradiction proves the asserted independence of $`B`$.

Finally reverse the conflict at $`p\in D`$ as above. A label in $`R`$ now occupies a position adjacent neither to $`p`$, by independence of $`B`$, nor to any image of $`A\setminus\{a\}`$, by the original disjointness in $`B`$. Thus that label lies outside the new set of positions covered by the images of $`A`$ and is different from the conflicting neighbor $`a`$. By (2) it must have an $`H`$-neighbor in $`\{a\}\cup R`$. It cannot be adjacent to $`a`$, so every $`(b-1)`$-subset $`R`$ of $`Z`$ has no isolated vertex in $`H[R]`$.

This is impossible for $`b=2`$ since $`R`$ is a singleton. For $`b\ge3`$ the pairwise disjoint neighborhoods of members of $`Z`$ imply that $`H[Z]`$ has maximum degree at most one. Since $`|Z|>b-1`$, we can choose $`R`$ containing a specified label but avoiding its only possible neighbor within $`Z`$. This final contradiction proves the theorem. $`\square`$
