# One more unit in the degree-sum packing bound

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`G,H`$ be simple graphs of the same positive order $`n`$, let $`b=\Delta(G)`$, and suppose $`H`$ is $`d`$-degenerate. Write $`S_i(J)`$ for the sum of the $`i`$ largest degrees of $`J`$, padded with zeros.

**Theorem.** If $`b\ge12`$ and $`d\ge2`$, then $`G,H`$ pack whenever
```math
 S_b(H)+S_d(G)\le n+1.
```
Here packing means a bijection mapping edges of one graph to nonedges of the other. A graph is $`d`$-degenerate if every nonempty subgraph has a vertex of degree at most $`d`$.

This goes one unit past the equality problem in [Kaul and Reiniger, Question 6](https://arxiv.org/pdf/2111.12762v1#page=3). It is a partial result on the maximum-degree problem. For instance it covers the Bollobás–Eldridge–Catlin bound $`n\ge ab+a+b`$ when $`H`$ is $`2`$-degenerate with maximum degree $`a`$, $`b\ge12`$ and $`a\ge b-1`$. There is no claim here for arbitrary graphs at the maximum-degree bound.

## Accounting at a single conflict

Suppose the theorem false. Take $`H`$ edge-minimal subject to nonpacking with $`G`$. We may assume $`H`$ has maximum degree at least two. Otherwise $`S_b(H)+b\le n`$, and the [forest classification](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bec-forest-endpoint.md) would require equality here and two vertices of degree $`b`$ in $`G`$, contrary to $`S_b(H)+S_d(G)\le n+1`$.

Both $`H`$ and $`G`$ have more than $`b`$ and $`d`$ nonisolated vertices respectively. Indeed if $`G`$ has $`g\le d`$ nonisolated vertices then $`S_d(G)\ge g+1`$. Place these vertices into $`H`$ one at a time. Each has at most $`S_b(H)`$ positions forbidden by earlier neighbors and at most $`g-1`$ occupied, a total less than $`n`$. The reverse argument uses a degeneracy order of $`H`$ with at most $`d`$ earlier neighbors per vertex, so at most $`S_d(G)`$ positions are forbidden at each step. Place isolates last.

Choose $`u`$ of minimum positive degree $`r`$ in $`H`$, so $`r\le d`$. Write $`A=N_H(u)`$. By deleting and then restoring an edge at $`u`$, we obtain a bijection $`f`$ from labels in $`H`$ to positions in $`G`$ whose sole conflict is an edge $`uv`$. Call any such bijection a state, allowing $`v`$ to vary in $`A`$. Put
```math
 p=f(u),\qquad D_i=N_G(f(i))\ (i\in A),\qquad
 B=\bigcup_{i\in A}D_i,\qquad T=f^{-1}(N_G(p)).
```
For each label $`x`$ write
```math
 s_x=|\{i\in A:f(x)\in D_i\}|,\qquad t_x=|N_H(x)\cap T|.
```
Then $`s_u=t_u=1`$ and $`s_x+t_x\ge1`$ for $`x\ne u,v`$, since otherwise interchanging $`u,x`$ gives a packing. Their mutual edge, if present, occupies the same unordered pair of positions. Thus
```math
 0\le s_v+t_v+\sum_{x\ne u,v}(s_x+t_x-1)
 =\sum_{i\in A}d_G(f(i))+\sum_{z\in T}d_H(z)-n\le1.
 \tag{1}
```
Any loss from $`S_d(G)`$ or $`S_b(H)`$ in the last two sums also uses up the one available unit.

Whenever $`x\ne u,v`$ has $`s_x=1,t_x=0`$, moving $`u`$ to $`f(x)`$ by a transposition gives another state. Its sole conflict is with the unique $`i`$ counted in $`s_x`$. This also holds for $`x\in A`$, since $`i\ne x`$ and $`ux`$ stays on its old pair of positions.

We first prove $`r=d`$. Otherwise $`S_d(G)-S_r(G)\ge1`$ by the support bound. All of (1) is then tight at zero, $`S_d(G)-S_r(G)=1`$, and every state has $`|T|=b`$. We can move $`u`$ to any of the $`S_r(G)=S_d(G)-1\ge b+d-2`$ positions of $`B`$, including its present position. Thus all these positions have degree $`b`$, which contradicts $`S_d(G)-S_r(G)=1`$.

Now all positive degrees in $`H`$ are at least $`d\ge2`$, so $`|T|=b`$ in every state by (1). Every member of $`T`$ is nonisolated, since otherwise replacing it by a positive-degree vertex would gain at least two units in the comparison with $`S_b(H)`$. At least $`S_d(G)-2\ge b+d-3`$ positions have $`s_x=1,t_x=0,x\ne v`$ or are $`p`$. Indeed losing one incidence from $`S_d(G)`$, having a repeated position, or seeing another obstruction at a covered position each consumes the one available unit. A repeat loses two simple positions. The allowed moves show that at least $`d`$ positions have degree $`b`$. Hence $`S_d(G)=db`$.

## Transposing two labels while keeping the conflict fixed

In any state let $`L`$ consist of the labels $`x\notin A\cup\{u\}`$ with $`s_x=1,t_x=0`$. We have $`|L|\ge db-d-3`$. For any disjoint subsets $`I,J`$ of $`L`$, at most $`|I|+|J|`$ pairs $`(i,j)\in I\times J`$ can fail to give a state by interchanging $`i,j`$ alone.

To see this, move $`u`$ to $`f(i)`$ first. In this new state the images of $`A`$ are unchanged, so every $`j\in J`$ still has $`s_j=1`$ and at most one has $`t_j>0`$, by (1). Except for that choice, $`j`$ can enter $`f(i)`$ without conflict with any fixed label. The same argument starting at $`j`$ has at most one exception per $`j`$. When both tests succeed, the transposition of $`i,j`$ is valid. Their mutual edge keeps its positions and neither label is adjacent to $`u`$ in $`H`$.

We claim that
```math
 |Q|\le3,\qquad Q=L\cap T.
 \tag{2}
```
Take $`P=L\setminus Q`$, with $`|P|\ge (d-1)b-d-2\ge5`$, since $`v\in T`$. Put $`W=\{x\ne v:f(x)\notin B\}`$. The neighborhoods in $`H`$ of the members of $`T`$ cover $`W`$. Apart from the incidence at $`u`$ from $`v`$, there is at most one extra incidence, including any repetition or any other incidence off $`W`$, by (1).

Fix $`x\in P`$. If interchanging $`i\in Q`$ and $`x`$ succeeds, the set $`W`$ is unchanged and $`x`$ replaces $`i`$ in $`T`$. Thus $`x`$ must cover all vertices of $`W`$ covered only by $`i`$ in the old state. If three distinct members of $`Q`$ could each be so replaced, let $`h`$ be the least of their three degrees in $`H`$. The three disjoint sets they cover privately in $`W`$ have total size at least $`3h-2`$. A repeated incidence can cost two private neighbors, and none of these members is $`v`$. But $`d_H(x)\le h+1`$ since the degree sum on $`T`$ is within one of $`S_b(H)`$. This is impossible for $`h\ge2`$. The transposition count therefore gives
```math
 (|P|-1)|Q|\le3|P|,
```
which proves (2).

## Reversing a conflict is impossible

Suppose a state has $`s_v=t_v=0`$. Interchanging $`u,v`$ keeps the sole conflict, so $`|D_v|=b`$. Also $`D_v`$ misses $`f(A)`$ since $`s_v=0`$. Put
```math
 R=f^{-1}(D_v)\setminus\{u\},\qquad R_0=(R\cap L)\setminus T .
```
At most one member of $`R`$ is outside $`L`$, by (1), so $`|R_0|\ge b-5`$ by (2). In the reversed state $`T`$ becomes $`T'=R\cup\{v\}`$, and $`B`$ becomes the union of $`N_G(p)`$ and all $`D_i`$ for $`i\ne v`$. Each $`s\in R_0`$ is outside this new cover, since originally $`s_s=1`$ and $`s\notin T`$. Hence $`s`$ has an $`H`$-neighbor in $`T'`$. It is not adjacent to $`v`$, since initially $`t_s=0`$.

In $`H[T']`$ all degrees are at most one with the possible exception of a single degree two. This follows from (1) in the reversed state, counting repeated incidences at labels in $`T'`$. Consequently there are at least $`|R_0|-3\ge b-8`$ distinct labels $`r'\in R\cap L`$, each the unique neighbor in $`T'`$ of some $`s(r')\in R_0`$. Indeed we lose at most one source of degree two, at most one through repetition of a neighbor, and at most one more by discarding the possible neighbor outside $`L`$ after repetitions have been removed. Call the set of these labels $`I`$.

Take $`J=L\setminus R`$, of size at least $`(d-1)b-d-2\ge5`$. Fix $`x\in J`$. If its exchange with $`r'\in I`$ gives a state, that state can still be reversed. The position of $`v`$ is unchanged, and any label newly entering $`T`$ is $`r'`$, which is not adjacent to $`v`$. After the reversal, the previously unique neighbor $`r'`$ in $`T'`$ has been replaced by $`x`$. The label $`s(r')`$ has stayed in place. Thus $`x`$ must be adjacent to $`s(r')`$.

For each fixed $`x`$ there can be at most two successful $`r'`$. Indeed, after any one successful exchange and reversal, each of the other witnesses $`s(r'')`$ from a successful choice has both $`x`$ and $`r''`$ as neighbors in the new set replacing $`T'`$. These are distinct repeated incidences, even if one witness itself has moved. By (1) at most one is possible. Our transposition count now gives $`(|J|-1)|I|\le3|J|`$, so $`|I|\le3`$. This contradicts $`|I|\ge b-8\ge4`$.

## The positions of the neighbors

It follows that $`s_v+t_v=1`$ in every state. Equation (1) forces all degrees at the images of $`A`$ to equal $`b`$, the sets $`D_i`$ to be disjoint, and the degree sum on $`T`$ to attain $`S_b(H)`$. In particular $`G[f(A)]`$ has maximum degree at most one. The neighborhoods in $`H`$ of the members of $`T`$ partition
```math
 (V(H)\setminus f^{-1}(B))\cup\{u\}.
 \tag{3}
```
Indeed every label different from $`u`$ has $`s_x+t_x=1`$.

Put $`U=B\setminus f(A)`$ and $`Z=f^{-1}(U)\setminus\{u\}`$. Every permutation of the labels on $`U`$ is available, since every transposition with $`u`$ there is allowed and fixes the images of $`A`$. Each $`i\in A`$ has at least $`b-1`$ positions in $`D_i\cap U`$, so can be made the conflicting neighbor. By (3) there are no $`H`$-edges between $`A`$ and $`Z`$.

The set $`U`$ is independent in $`G`$. Otherwise place $`u`$ at an endpoint of an internal edge. The resulting $`T`$ contains some but not all members of $`Z`$, since $`|Z|\ge db-d-1>b`$. Exchange any such member with one outside $`T`$. By (3) and cancellation of the unchanged parts of the partition the two labels have identical $`H`$-neighborhoods. Arbitrary permutations now show that all of $`Z`$ have a common neighborhood $`M`$. Its size is at least $`d`$, since the members of $`T`$ are nonisolated and all positive degrees are at least $`d`$. It is at most $`d`$ by degeneracy, since $`M,Z`$ are disjoint and $`|Z|>d`$. Each member of $`M`$ has degree at least $`|Z|>d`$, so it belongs to every maximizing set $`T`$ that contains a member of $`Z`$. Moreover the degree of the $`b`$-th largest vertex is at most $`d`$, so every such higher degree belongs to every maximizing set $`T`$. But all labels in $`M`$ are fixed outside $`U`$ (also $`u`$ has no neighbor in $`Z`$). They would be adjacent in $`G`$ to each possible position of $`u`$ in $`U`$, impossible since $`|U|>b`$.

The set $`f(A)`$ is independent as well. Suppose $`f(i)f(j)`$ is an edge for $`i,j\in A`$. Put $`u`$ at $`p\in D_i\cap U`$, making $`i`$ its conflicting neighbor. Exchange $`u`$ with $`j`$, allowed since $`s_j=1,t_j=0`$. The new $`T`$ consists of $`i`$ and the $`b-1`$ labels at $`D_j\setminus\{f(i)\}`$, which can be any $`(b-1)`$-subset $`P`$ of $`Z`$. Every position occupied by a member of $`P`$ is outside the new $`B`$, by disjointness of the old $`D`$ sets and independence of $`U`$. By (3) and the absence of edges between $`A`$ and $`Z`$, every member of $`P`$ has exactly one neighbor in $`P`$. This cannot hold for all such subsets. Keeping one member fixed and varying the other $`b-2`$ members would make it adjacent either to all other labels of $`Z`$ or to none, and $`b-2>1`$.

## A placement inside two neighborhoods

We now have $`U=B`$ and $`m=|Z|=db-1`$. Put $`R=V(H)\setminus(Z\cup\{u\})`$. Keep the placement of $`R`$ fixed. For $`t\in R`$ write $`D_t=N_G(f(t))\cap B`$, extending the old notation, and let $`K`$ be the set of $`t`$ for which $`D_t\ne\varnothing`$. In particular $`A\subseteq K`$. For each $`q\in B`$, put $`T_q=\{t\in K:q\in D_t\}`$. By placing $`u`$ at $`q`$ and using (3), we obtain the following facts.

* $`T_q`$ has size $`b`$ and attains $`S_b(H)`$. There are no edges of $`H`$ between $`K`$ and $`Z`$.
* For each $`x\in R\cup\{u\}`$ the sets $`D_t`$ for $`t\in N_H(x)\cap K`$ partition $`B`$, since for each $`q`$ exactly one of these neighbors belongs to $`T_q`$. In particular $`x`$ has at least $`d`$ neighbors in $`K`$. If exactly $`d`$, their sets all have size $`b`$. Call such sets full.
* Each member of $`K`$ belongs to some but not all $`T_q`$, since $`|D_t|\le b\lt db`$. Thus all members of $`K`$ have degree equal to the $`b`$-th largest degree $`a`$ of $`H`$, and $`a`$ is the maximum degree. A vertex of higher degree would have to be in every $`T_q`$. Moreover $`a\ge d+1`$, since each member of $`A`$ is adjacent to $`u`$ in addition to at least $`d`$ vertices of $`K`$.

Let $`X`$ be the labels outside $`K`$ in $`R\cup\{u\}`$ with exactly $`d`$ neighbors in $`K`$. In the subgraph on $`(R\cup\{u\})\setminus X`$, every vertex outside $`K`$ has at least $`d+1`$ neighbors in $`K`$. By degeneracy some $`v\in K`$ has degree at most $`d`$ in this subgraph, hence exactly $`d`$, all its neighbors there in $`K`$. Its other $`t=a-d\ge1`$ neighbors form a set $`X_v\subseteq X`$. In particular $`D_v`$ is full, and the sets $`D_z`$ of the $`d`$ neighbors $`z`$ of $`v`$ in $`K`$ are full and partition $`B`$. Choose one such $`z`$ with
```math
 |D_v\cap D_z|\ge b/d.
```

Choose $`x\in X_v`$ minimizing $`k=|N_H(x)\cap Z|`$. There are two distinct labels $`y,y'\in Z`$ nonadjacent to $`x`$ and with degrees at most $`3d-1`$ in $`H[Z]`$. To see this, note that $`k\le t`$ since each member of $`X_v`$ already has $`d`$ neighbors in $`K`$. Write $`E`$ for the number of edges in $`H[Z]`$. By degeneracy on $`Z`$ and on $`Z\cup X_v`$,
```math
 E\le dm,\qquad E+kt\le d(m+t).
```
If the assertion fails then $`2E\ge3d(m-k-1)`$. For $`k\le d`$ this contradicts $`m>3d+3`$. For $`k>d`$ we have $`E\le dm-k(k-d)`$, also impossible since
```math
 dm-3d-5dk+2k^2\ge dm-3d-25d^2/8>0.
```

First put $`x`$ in the block $`B`$ in place of $`u`$, sending $`u`$ to the old position of $`x`$ if they differ. Also put $`v,z`$ in $`B`$ and move $`y,y'`$ to the old positions of $`v,z`$ respectively. These specifications mean that the new set of labels on $`B`$ is
```math
 (Z\setminus\{y,y'\})\cup\{x,v,z\}.
```
Place $`x,z`$ in $`D_v`$ and $`v`$ in $`D_z`$ at distinct positions. This avoids conflicts with all unchanged labels. Indeed for $`x,z`$ the only neighbor in $`K`$ blocking a position in $`D_v`$ was $`v`$, and similarly for $`v`$ on $`D_z`$. A label in $`R\setminus K`$ has no image neighbor in $`B`$. If $`u`$ has moved outside $`B`$, its new position has no neighbor in $`B`$, and every unchanged neighbor of $`u`$ has all its image neighbors in $`B`$.

The old positions of $`v,z`$ each have their entire neighborhood in $`B`$. Thus $`y,y'`$ create no conflict outside $`B`$. They have no $`H`$-edge to $`v,z`$ or $`x`$. It remains to place their neighbors among the other labels of $`Z`$ outside $`D_v,D_z`$ respectively.

For $`d=2`$ put $`x,v,z`$ all in $`D_v\cap D_z`$, which has at least six positions. For $`d\ge3`$ the previous choices suffice. There are at least $`(d-2)b+b/d\ge3d-1`$ free places outside $`D_v\cup D_z`$. Each separate complement has at least $`(d-1)b-3`$ free places, or $`b`$ for $`d=2`$. The union of the two complements has at least as many. In both cases this last lower bound is at least $`6d-2`$. Place the common neighbors first in the common complement. Each of the two remaining groups has enough places in its own complement, and the union has enough places for both together, so a disjoint choice exists by Hall's theorem. Fill the other places in $`B`$ arbitrarily. No edge within $`B`$ can be a conflict. This gives the required packing, a contradiction. $`\square`$

## Proof checks

Three independent Codex readers checked the written argument of 27 December 2026. One checked the transposition count through the exclusion of reversible conflicts, another checked the positions and the final placement, and one checked the complete proof. They used the [forest classification](https://github.com/1337isnot1337/solved-conjectures/blob/0079739dbb0beb2f8e22546fb8f247d4c25a6887/research/bec-forest-endpoint.md). The subsequent clarification specifies which labels occupy positions outside the new union of neighborhoods.
