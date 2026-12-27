# Induced embeddings in path irregular graphs for each even length

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question

A connected graph is $`k`$-path irregular if the endpoints of each path of exactly $`k`$ edges have different degrees in the graph. Throughout, graphs are finite and simple. The vertices of a path are distinct. The path may have chords, and its endpoints may also be joined by a shorter path.

In *K-Path Irregular Graphs*, Congressus Numerantium **65** (1988), 201–210, Y. Alavi, A. J. Boals, G. Chartrand, O. R. Oellermann and P. Erdős ask which even integers $`k\ge2`$ allow every graph to occur as an induced subgraph of a $`k`$-path irregular graph. See Problem 3 on p. 209, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=9>.

**Theorem.** Every even integer $`k\ge2`$ works. For each such $`k`$ and each graph $`G`$ there is a connected graph $`H`$ containing $`G`$ as an induced subgraph such that every path of length $`k`$ in $`H`$ has endpoints of different degrees in $`H`$.

For $`k=2t`$ with $`t\ge2`$, we can require the same $`H`$ to be $`\ell`$-path irregular for every length in

```math
S_t=\{2t\}\cup\{\ell\ge1:\ \ell\text{ is odd and }\ell\le 3t-2\}.
```

For example, $`S_2=\{1,3,4\}`$ and $`S_3=\{1,3,5,6,7\}`$. We prove this assertion first. Section 4 recalls the theorem of Alavi, Chartrand, Chung, Erdős, Graham and Oellermann for $`k=2`$.

## 2. Growing the trees

Adjoin one vertex to $`G`$ and join it to every vertex of $`G`$. This gives a connected graph $`B`$ even when $`G`$ is empty. Number its vertices $`b_1,\ldots,b_N`$, where $`N=|V(G)|+1`$. We attach a rooted tree to each $`b_i`$, using $`b_i`$ as its root. Each new vertex has a single parent. There are no other new edges.

Give each vertex whose depth is a multiple of $`t`$, including each root, a positive integer called its *rank*. The rank of a vertex will prescribe the degrees of its descendants exactly $`t-1`$ steps below it. For example, when $`t=2`$, all children of a vertex of rank 3 will have degree 3. Each of those children will in turn have two children, of ranks 1 and 2.

Grow the trees in order of increasing depth, starting with the roots at depth zero. Write $`d(x)`$ for the degree we prescribe for $`x`$ in the finished graph.

* Give $`b_i`$ rank $`i`$ and degree $`N+i`$. Add $`N+i-\deg_B(b_i)`$ children to it. This number is at least $`i+1`$.
* Call depths $`jt-1`$ with $`j\ge1`$ the *special levels*. For each vertex $`x`$ on a special level, go up $`t-1`$ edges and set $`d(x)`$ equal to the rank found there.
* At every other positive depth, give each vertex a degree greater than $`2N`$, using the next unused integer each time across all the trees.
* Each nonroot vertex $`x`$ gets $`d(x)-1`$ children. If $`x`$ is on a special level and $`d(x)=q`$, give these children distinct ranks $`1,\ldots,q-1`$. For $`q=1`$ there are no children.

Thus a rank is assigned when its vertex is created. The degree of a nonroot vertex with a rank comes from the third rule. In particular the rank and the degree of that vertex play different roles.

Every level is finite by induction. Along a downward path, a vertex of rank $`q`$ can have only smaller ranks exactly $`t`$ steps below it. Indeed the parents of those vertices have degree $`q`$. Hence at depth $`jt`$ each rank is at most $`N-j`$. No vertex reaches depth $`Nt`$, since all ranks are positive. This proves finiteness, and the child counts realize every prescribed degree. The result is connected and simple, and no edge between two vertices of $`G`$ has changed.

## 3. Paths between vertices of equal degree

Take distinct vertices $`x,y`$ of equal degree. Both must be on special levels. Their degrees are at most $`N`$, whereas all degrees off those levels are greater than $`N`$ and occur only once.

Go up $`t-1`$ edges from $`x`$ and from $`y`$ to vertices $`u`$ and $`v`$, respectively. These two vertices have the same rank.

**Different trees.** Every path from $`x`$ to $`y`$ goes through the two roots. Its portion in $`B`$ has positive length. Since different roots have different ranks, at least one of $`u,v`$ has depth at least $`t`$. The path therefore has length at least

```math
(t-1)+(2t-1)+1=3t-1.
```

This bound applies to every choice of route in $`B`$.

**One tree.** The only way out of the tree is through its root. A path leaving it and returning would repeat the root. Thus the unique tree path is the only path to check.

If $`u=v`$, the two endpoints are at the same depth and their path has even length at most $`2(t-1)`$. Otherwise neither of $`u,v`$ can be an ancestor of the other, since ranks decrease strictly along a descent through successive rank levels. Their descendant trees are disjoint. Consequently the path from $`x`$ to $`y`$ consists of the two segments of length $`t-1`$ and the tree path from $`u`$ to $`v`$.

* At equal depths, $`u`$ and $`v`$ cannot be siblings, since a common parent would have given them different ranks. Their path has even length at least 4, giving an even length of at least $`2t+2`$ from $`x`$ to $`y`$.
* At different depths, the depth difference is at least $`t`$. From the shallower vertex the path must first go up at least one edge, then make up that ascent on the way down. It takes at least $`t+2`$ edges from $`u`$ to $`v`$, hence at least $`3t`$ from $`x`$ to $`y`$.

None of the possible lengths belongs to $`S_t`$. This proves the simultaneous assertion and covers every even $`k\ge4`$.

## 4. The known case of two edges

A graph has the required endpoint property for length two precisely when the neighbors of each vertex have pairwise distinct degrees. A connected graph with this property is called *highly irregular*. We give the construction from Theorem 1 of Y. Alavi, G. Chartrand, F. R. K. Chung, P. Erdős, R. L. Graham and O. R. Oellermann, *Highly Irregular Graphs*, Journal of Graph Theory **11** (1987), 235–249, pp. 238–239, <https://doi.org/10.1002/jgt.3190110214>, <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf#page=4> and <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf#page=5>.

Write $`n=|V(G)|`$. For $`n\le1`$ take a single vertex. For $`n\ge2`$, number the vertices of $`G`$ from 1 to $`n`$. Make two rows of vertices $`v_1,\ldots,v_n`$ and $`v'_1,\ldots,v'_n`$.

For each $`i\lt j`$, put two edges between columns $`i`$ and $`j`$. If $`ij`$ is an edge of $`G`$, use $`v_iv_j`$ and $`v'_iv'_j`$. Otherwise use $`v_iv'_j`$ and $`v'_iv_j`$. Join the two vertices within each column except the last. Finally, for each $`1\le j\le n-2`$, add two vertices $`w_j,w'_j`$. Join $`w_j`$ precisely to $`v_1,\ldots,v_j`$, and $`w'_j`$ precisely to $`v'_1,\ldots,v'_j`$.

Each row of original vertices induces $`G`$. Column 1 is joined internally and its two vertices together reach both vertices of every other column. Each added vertex has a neighbor, so the graph is connected. Its order is $`2n+2(n-2)=4n-4`$.

Each vertex in column $`i`$ has one neighbor in each other column. For $`i\lt n`$ it also has its partner and $`n-1-i`$ added neighbors. For $`i=n`$ it has neither. Thus

```math
\deg v_i=\deg v'_i=2n-1-i,\qquad
\deg w_j=\deg w'_j=j.
```

The two ranges of degrees are disjoint. Equal degrees occur only in corresponding pairs. A vertex in another column sees just one member of an original pair, and a vertex within the pair cannot see itself. Each added vertex sees just one row. Conversely no original vertex sees both members of an added pair, and no two added vertices are adjacent. Hence no equal-degree pair has a common neighbor. This proves the case $`k=2`$ and completes the answer to Problem 3.

## 5. Which lengths does the tree construction guarantee?

For fixed $`t\ge2`$, $`S_t`$ is exactly the set of positive lengths that work for every input under the rules of §2. To see this, we give paths between leaves for all the omitted lengths. We may take $`G`$ to be a clique, so that $`B`$ is a clique as large as needed.

In the first tree, all vertices at depth $`t-1`$ are leaves. For $`1\le s\lt t`$, let two branches split at depth $`t-1-s`$ and continue to such leaves. This gives length $`2s`$. The split is possible because the root has at least two children and every intervening vertex has degree greater than $`2N`$.

In the second tree, all vertices at depth $`t-1`$ have degree 2. Each has one child of rank 1, so each has a leaf below it at depth $`2t-1`$. Choose two branches splitting at any depth $`a`$ from 0 to $`t-2`$ and follow them to these leaves. The length $`2(2t-1-a)`$ ranges over the even numbers from $`2t+2`$ to $`4t-2`$.

Finally take a leaf at depth $`t-1`$ in the first tree and one at depth $`2t-1`$ in the second. For any $`L\ge3t-1`$, join the roots by a simple path of $`L-(3t-2)`$ edges in a sufficiently large clique $`B`$. The two leaves are then joined by a path of length $`L`$. This accounts for every length outside $`S_t`$. It places no restriction on what other constructions can achieve.

## 6. A separate bound on the order

Using a fresh degree at each vertex outside the special levels can make the trees very large. We now reuse some degrees. For $`t\ge2`$ this gives a host for length $`2t`$ and every shorter positive odd length with

```math
\Delta(H)\le D=tN+(N-1)(tN+2t),\qquad
|V(H)|\le N\sum_{j=0}^{Nt-1}D^j.
```

For fixed $`t`$ the latter bound is $`N^{O_t(N)}`$ as $`N\to\infty`$. This variant has a shorter list of guaranteed lengths when $`t\ge3`$.

Keep the roots, the ranks, the special levels and all child counts as functions of the prescribed degrees. Change only how degrees are chosen at positive depths outside the special levels. Call these depths ordinary.

At ordinary depth $`s`$ with $`1\le s\le t-2`$ use degree $`(s+1)N+i`$ throughout the tree of $`b_i`$. The ranges for the first $`t`$ depths, including the roots and the first special level, are disjoint and all lie in $`[1,tN]`$.

Now consider an ordinary depth $`r\ge t`$. Group the vertices there by their ancestor $`w`$ at depth $`r-t`$. Within each nonempty group, choose a path from its root through $`w`$ to a vertex in the group. Exclude the degrees on this path at depths

```math
\max(0,r-2t),\ldots,r-1.
```

Assign the smallest available integers greater than $`tN`$, one per child of $`w`$ that leads to the group, with distinct integers for distinct children. A vertex in the group takes the integer assigned to the child through which it descends. Different groups may reuse integers.

**Why the exclusions are well defined.** At every depth $`s\lt t`$ the degree depends only on the root and $`s`$. For $`t\le s\lt r`$, the degree at depth $`s`$ is determined by the ancestor at depth $`s-t+1`$. At a special level this ancestor supplies the rank. At an earlier ordinary level it is the child that received the integer for that group. Since $`s-t+1\le r-t`$, all paths under consideration agree through that ancestor. This proves by induction that the degrees to exclude are already known and independent of the chosen path. The rank decrease still bounds the depth by $`Nt-1`$.

**Checking repeated degrees.** Only the special levels use degrees in $`[1,N]`$, and the path argument of §3 still applies to pairs on those levels. Root degrees occur once. Equal degrees from ordinary depths below $`t`$ occur only at a common depth in a single tree, so the path is even and has length at most $`2t-4`$.

It remains to compare two vertices at ordinary depths at least $`t`$. If the trees differ, each path costs at least $`2t+1`$ edges. In one tree, vertices at a common depth $`r`$ have even path length. Length $`2t`$ would force the paths from the root to split at depth $`r-t`$. The two different children there received distinct integers.

For different depths $`s\lt r`$ in one tree, let $`a`$ be the depth of the last common vertex on the paths from the root. If the length is at most $`2t`$, then

```math
(r-s)+2(s-a)\le 2t,\qquad
s\ge r-2t,\qquad a\ge s-t+1.
```

The last inequality follows since $`r-s\ge1`$ and $`s-a`$ is an integer. The shallower endpoint thus has the same degree as the depth-$`s`$ ancestor of the deeper endpoint. That degree was excluded at depth $`r`$.

**Size.** At most $`2t`$ integers are excluded and at most $`d(w)`$ children need integers, even at a root. Each degree chosen for the group is therefore at most $`d(w)+tN+2t`$. Going back in steps of $`t`$ from depth at most $`Nt-1`$ takes at most $`N-1`$ steps to reach a depth below $`t`$, where the degree is at most $`tN`$. This gives the asserted $`D`$. Starting with $`N`$ roots and allowing at most $`D`$ children per vertex gives the stated order bound.
