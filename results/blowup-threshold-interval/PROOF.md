# Every rational number in [2/5, 1/2) is a blowup threshold

Graphs are finite and simple. A graph is $`H`$-free if it has no subgraph isomorphic to $`H`$, and it is *maximal* $`H`$-free if in addition every new edge on the same vertex set creates a copy of $`H`$. A *blowup* of $`F`$ arises when every vertex of $`F`$ is replaced by an independent set, possibly empty, and every edge by a complete bipartite graph. The [blowup threshold](https://arxiv.org/pdf/2610.39759#page=16) $`\delta_B(H)`$ is the infimum of all $`\alpha\ge0`$ for which there is an $`H`$-free graph $`F`$ such that every maximal $`H`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$ is a blowup of $`F`$.

[Conjecture 4.8 of Huang and Liu](https://arxiv.org/pdf/2610.39759#page=17) says that there is a non-degenerate interval $`I\subseteq(0,1]`$ such that every rational number in $`I`$ is the blowup threshold of some graph.

**The graphs.** Let $`k\ge2`$ and $`N\ge k-1`$ be integers, and let $`t=2N+2k+1`$. The graph $`H_{k,N}`$ consists of

- an independent set $`U`$ of $`t`$ vertices, $`k`$ disjoint edges $`f_1,\dots,f_k`$, and all edges between $`U`$ and the $`2k`$ ends of the $`f_j`$. Call this part $`J`$.
- $`N`$ disjoint triangles, each joined to one fixed vertex $`w\in U`$ by a path of length 3. These paths have only $`w`$ in common, and their other ends are one vertex of each triangle.

This graph is connected and has chromatic number 3.

**Theorem 1.** Let $`d^*=\dfrac{N+k}{3N+k+2}`$. Then $`d^*\le\delta_B(H_{k,N})\le\max\left(\tfrac25,d^*\right)`$.

**Corollary 2.** Every rational number in $`[\frac25,\frac12)`$ is the blowup threshold of a graph with chromatic number 3. So Conjecture 4.8 is true with $`I=[\frac25,\frac12)`$.

*Proof.* Let $`\frac ab\in[\frac25,\frac12)`$ with positive integers $`a,b`$, so $`2b\le5a`$ and $`2a\le b-1`$. Put $`k=3a-b+1`$ and $`N=b-a-1`$. Then $`N-(k-1)=2b-4a-1\ge1`$. Also $`3a-b\ge\frac a2>0`$, so $`k\ge2`$. Finally $`N+k=2a`$ and $`3N+k+2=2b`$, so $`d^*=\frac ab\ge\frac25`$, and Theorem 1 gives $`\delta_B(H_{k,N})=\frac ab`$. $`\square`$

Throughout, $`H=H_{k,N}`$, $`\kappa=k-1`$ and $`K=k+N`$. Then

```math
d^*=\frac{K}{3K-2\kappa},\qquad d^*<\tfrac12,
```

the second because $`K=\kappa+1+N>2\kappa`$. The graph $`H`$ contains $`K`$ disjoint triangles: the $`N`$ given ones, and each $`f_j`$ with its own vertex of $`U`$.

## The upper bound

Let $`\max(\frac25,d^*)\lt d<\frac12`$. We show that there is a number $`C`$ such that every maximal $`H`$-free graph $`G`$ with $`\delta(G)\ge d|G|`$ is a blowup of an $`H`$-free graph with at most $`C`$ vertices. This is enough: let $`F`$ be the disjoint union of all $`H`$-free graphs with at most $`C`$ vertices, up to isomorphism. It is $`H`$-free because $`H`$ is connected, and every such $`G`$ is a blowup of $`F`$. So $`\delta_B(H)\le d`$.

A graph is a blowup of itself, so we may assume that $`n=|G|`$ is large. Let $`\beta>0`$ be a small constant that depends only on $`d,k,N`$. We write $`O(\beta)`$ for a quantity of absolute value at most $`c\beta`$, where $`c`$ depends only on $`d,k,N`$.

**Step 1. The partition.** For large $`n`$ the graph $`G`$ becomes bipartite after the deletion of at most $`\beta^5n^2`$ edges. Indeed, $`H`$ is a subgraph of a blowup of a triangle, so $`G`$ has only $`o(n^3)`$ triangles. Let $`\gamma>0`$ be small. By the triangle removal lemma we can delete $`\gamma n^2`$ edges and obtain a triangle-free graph. At most $`2\sqrt\gamma n`$ vertices lose more than $`\sqrt\gamma n`$ edges. Delete these vertices as well. The remaining graph has minimum degree at least $`(d-3\sqrt\gamma)n>\frac25n`$, so it is bipartite by the [Andrásfai–Erdős–Sós theorem](https://doi.org/10.1016/0012-365X(74)90133-2). At most $`(\gamma+2\sqrt\gamma)n^2`$ edges were lost.

Let $`V(G)=A\cup B`$ be a partition with as few edges inside the parts as possible, and let $`\Gamma`$ be the graph of all edges inside the parts. So $`\Gamma`$ has at most $`\beta^5n^2`$ edges, and every vertex has at most as many neighbours in its own part as in the other part. Let $`T`$ be the set of vertices with at least $`\beta n`$ neighbours in their own part. Then $`|T|\le2\beta^4n`$.

Let $`|A|=an`$ and $`|B|=bn`$ with $`a\le b`$. A vertex outside $`T`$ has at least $`(d-\beta)n`$ neighbours in the other part. So $`a\ge d-\beta`$. Write

```math
a=d+s,\qquad b=1-d-s,\qquad -\beta\le s\le\tfrac12-d,
```

```math
\lambda_A=2d-b=3d-1+s,\qquad\lambda_B=2d-a=d-s,\qquad\lambda_B-\lambda_A=b-a\ge0 .
```

Both $`\lambda_A`$ and $`\lambda_B`$ are at least $`3d-1-\beta>\frac16`$. Two vertices of $`A\setminus T`$ have at least $`(\lambda_A-2\beta)n`$ common neighbours in $`B`$, and two vertices of $`B\setminus T`$ have at least $`(\lambda_B-2\beta)n`$ common neighbours in $`A`$.

**Step 2. Objects.** An *object* is a vertex of $`T`$ or an edge of $`\Gamma-T`$. For every object $`o`$ we define sets $`A(o)\subseteq A`$ and $`B(o)\subseteq B`$.

- If $`o=xx'`$ is an edge inside $`A`$, then $`B(o)`$ is the set of common neighbours of $`x`$ and $`x'`$ in $`B`$, and $`A(o)=\emptyset`$.
- If $`o=xx'`$ is an edge inside $`B`$, then $`A(o)`$ is the set of common neighbours of $`x`$ and $`x'`$ in $`A`$, and $`B(o)=\emptyset`$.
- If $`o=p\in T`$, then $`B(p)`$ is the set of all $`u\in N_B(p)`$ with at least $`\beta^3n`$ neighbours in $`N_A(p)`$, and $`A(p)`$ is the set of all $`u\in N_A(p)`$ with at least $`\beta^3n`$ neighbours in $`N_B(p)`$.

**Lemma 3.** For every object, $`\lambda_B|B(o)|+\lambda_A|A(o)|\ge\left(d(3d-1)+s^2-O(\beta)\right)n`$.

*Proof.* First,

```math
\lambda_A\lambda_B=d(3d-1)+s(1-2d)-s^2=d(3d-1)+s^2+s(1-2d-2s)\ge d(3d-1)+s^2-O(\beta), \tag{1}
```

because $`1-2d-2s\ge0`$ and $`s\ge-\beta`$. If $`o`$ is an edge inside $`A`$, then $`\lambda_B|B(o)|\ge\lambda_B(\lambda_A-2\beta)n`$. If it is an edge inside $`B`$, then $`\lambda_A|A(o)|\ge\lambda_A(\lambda_B-2\beta)n`$. So (1) proves the claim for edges.

Now let $`o=p\in T`$, with $`xn`$ neighbours in $`B`$ and $`yn`$ neighbours in $`A`$. Then $`x+y\ge d`$, and $`x,y\ge\beta`$ since $`p`$ has at least as many neighbours in the other part as in its own. We need two bounds for $`B(p)`$:

```math
|B(p)|\ge(x+d-b-O(\beta))n,\qquad\text{and}\quad|B(p)|\ge(x-O(\beta))n\ \text{ if }\ y\ge a-d+2\beta. \tag{2}
```

For the first one we may assume $`x+d-b-\beta>0`$. Each vertex of $`N_A(p)\setminus T`$ has at least $`(d-\beta)n`$ neighbours in $`B`$, so at least $`(x+d-b-\beta)n`$ in $`N_B(p)`$. Counting the edges between $`N_A(p)`$ and $`N_B(p)`$ gives

```math
(y-2\beta^4)\,(x+d-b-\beta)\,n^2\le|B(p)|\,yn+\beta^3n^2 ,
```

and division by $`yn\ge\beta n`$ proves the first bound. For the second one, a vertex of $`N_B(p)\setminus T`$ has at least $`(d-\beta)n`$ neighbours in $`A`$, so at least $`(y+d-a-\beta)n\ge\beta n`$ in $`N_A(p)`$, and it belongs to $`B(p)`$. In the same way

```math
|A(p)|\ge(y+d-a-O(\beta))n,\qquad\text{and}\quad|A(p)|\ge(y-O(\beta))n\ \text{ if }\ x\ge b-d+2\beta. \tag{3}
```

Let $`\Lambda=(\lambda_B|B(p)|+\lambda_A|A(p)|)/n`$.

*Case 1: $`x\ge b-d+2\beta`$ and $`y\ge a-d+2\beta`$.* Then $`\Lambda\ge\lambda_Bx+\lambda_Ay-O(\beta)\ge\lambda_Ad-O(\beta)=d(3d-1)+ds-O(\beta)`$. This is enough, since $`s\le\frac12-d\le d`$ gives $`ds\ge s^2`$ for $`s\ge0`$, and for $`s<0`$ both terms are $`O(\beta)`$.

*Case 2: $`x\lt b-d+2\beta`$.* Then $`y>2d-b-2\beta=3d-1+s-2\beta\ge s+2\beta=a-d+2\beta`$. By (2) and (3),

```math
\Lambda\ge\lambda_Bx+\lambda_A(y+d-a)-O(\beta)\ge\lambda_Bx+\lambda_A(\lambda_B-x)-O(\beta)\ge\lambda_A\lambda_B-O(\beta),
```

and (1) applies.

*Case 3: $`y\lt a-d+2\beta=s+2\beta`$.* Then $`x>d-s-2\beta\ge1-2d-s+2\beta=b-d+2\beta`$. By (2) and (3),

```math
\Lambda\ge\lambda_B(x+d-b)+\lambda_Ay-O(\beta)\ge\lambda_B(\lambda_A-y)+\lambda_Ay-O(\beta)=\lambda_A\lambda_B-(b-a)y-O(\beta).
```

Here $`(b-a)y\le(1-2d-2s)(s+2\beta)=s(1-2d)-2s^2+O(\beta)`$. With the first equation in (1) we get $`\Lambda\ge d(3d-1)+s^2-O(\beta)`$. $`\square`$

**Step 3. There are fewer than $`K`$ disjoint objects.** Suppose that $`o_1,\dots,o_K`$ are pairwise disjoint objects.

*Some $`k`$ of them share many points.* Let $`P_B`$ be the set of points that lie in at least $`k`$ of the sets $`B(o_i)`$, and $`P_A`$ the set of points in at least $`k`$ of the sets $`A(o_i)`$. Suppose that both have at most $`\beta n`$ elements. Then $`\sum_i|B(o_i)|\le(\kappa b+K\beta)n`$ and $`\sum_i|A(o_i)|\le(\kappa a+K\beta)n`$. By Lemma 3,

```math
K\left(d(3d-1)+s^2\right)\le\kappa(\lambda_Bb+\lambda_Aa)+O(\beta).
```

Since $`a+b=1`$, we have

```math
\lambda_Bb+\lambda_Aa=2d-2ab=2\left(d^2-s(1-2d)+s^2\right)\le2d^2-2s^2+O(\beta),
```

where the last step uses $`s(1-2d-2s)\ge-O(\beta)`$ again. So $`Kd(3d-1)\le2\kappa d^2+O(\beta)`$, that is, $`d(3K-2\kappa)\le K+O(\beta)`$. This is false for small $`\beta`$, because $`d>d^*`$.

So one of the sets has more than $`\beta n`$ elements. The roles of $`A`$ and $`B`$ are the same from here on, so let it be $`P_B`$. There are at most $`2^K`$ choices of $`k`$ objects. For small $`\beta`$ there are therefore a set $`S`$ of $`k`$ of the objects and a set $`W\subseteq B\setminus T`$ of at least $`2^{-K-1}\beta n`$ vertices with $`W\subseteq B(o)`$ for all $`o\in S`$. In particular no object in $`S`$ is an edge inside $`B`$.

*A copy of $`J`$.* For each $`p\in S\cap T`$ in turn we choose $`q_p\in N_A(p)\setminus T`$ and replace $`W`$ by $`W\cap N(q_p)`$. Every $`u\in W`$ has at least $`\beta^3n`$ neighbours in $`N_A(p)`$, and at most $`2\beta^4n+O(1)`$ of them are in $`T`$, in one of the objects, or chosen before. By averaging, some allowed $`q_p`$ is adjacent to at least $`\frac12\beta^3|W|`$ vertices of $`W`$. In the end $`W`$ still has linear size. The edges of $`S`$ and the edges $`pq_p`$ are $`k`$ disjoint edges, and all their ends are adjacent to all of $`W`$. Let $`U`$ consist of $`t`$ vertices of $`W`$ that are in no object. This is a copy of $`J`$ if we ignore edges inside $`U`$. Let $`w`$ be a vertex of $`U`$. It is in $`B\setminus T`$.

*The triangles and paths.* For each of the remaining $`N`$ objects we find a triangle that contains the object, a vertex of $`A\setminus T`$ and a vertex of $`B\setminus T`$. In each choice below there are at least $`\frac12\beta^3n`$ possibilities outside $`T`$. So we can avoid the vertices of all objects and all vertices used before.

- For an edge $`xx'`$ inside $`A`$ take a common neighbour in $`B\setminus T`$. For an edge inside $`B`$ take a common neighbour in $`A\setminus T`$.
- For $`p\in T`$, Lemma 3 shows that $`B(p)`$ or $`A(p)`$ has at least $`\beta n`$ elements. If it is $`B(p)`$, take $`u\in B(p)\setminus T`$ and then a neighbour $`q\in N_A(p)\setminus T`$ of $`u`$. If it is $`A(p)`$, exchange $`A`$ and $`B`$.

Let $`v`$ be a vertex of the triangle in $`A\setminus T`$. Take $`y\in N_A(w)\setminus T`$ and then a common neighbour $`z\in B\setminus T`$ of $`y`$ and $`v`$. This gives the path $`w\,y\,z\,v`$ of length 3. Altogether we have found a copy of $`H`$ in $`G`$, a contradiction.

**Step 4. $`G`$ is a bounded blowup.** Let $`G'`$ arise from $`G`$ by adding all missing edges between $`A`$ and $`B`$ and all missing edges with an end in $`T`$. A triangle of $`G'`$ that avoids $`T`$ has two vertices in the same part, and these form an edge of $`\Gamma-T`$. So a family of disjoint triangles in $`G'`$ gives a family of equally many disjoint objects, and by Step 3 it has fewer than $`K`$ members. But $`H`$ contains $`K`$ disjoint triangles. So $`G'`$ is $`H`$-free, and $`G'=G`$ since $`G`$ is maximal.

Let $`Z`$ be the set of all ends of a maximal matching in $`\Gamma-T`$. Then $`|T\cup Z|\le2K`$, and every edge of $`\Gamma-T`$ has an end in $`Z`$. A vertex $`v\in A\setminus(T\cup Z)`$ is adjacent to all of $`T`$, to all of $`B`$, and to some vertices of $`Z\cap A`$, and to nothing else. So two such vertices with the same neighbours in $`Z\cap A`$ are not adjacent and have the same neighbourhood in $`G`$. The same holds for $`B`$. Hence $`G`$ is a blowup of an induced subgraph with at most $`C=2K+2\cdot2^{2K}`$ vertices. This subgraph is $`H`$-free. $`\square`$

## The lower bound

Let $`M=N+1`$. Then $`M>\kappa`$ and $`K=M+\kappa`$, so $`d^*=\dfrac{M+\kappa}{3M+\kappa}`$.

**The graph.** For positive integers $`L`$ and $`h`$ let $`G=G(L,h)`$ have the vertex set $`A\cup B`$ with

- $`A=\{s_1,s_1',\dots,s_N,s_N'\}\cup\{p\}\cup A_0\cup A_*`$, where $`A_0=\{a_1,\dots,a_h\}`$ and $`|A_*|=(M+\kappa)L`$,
- $`B=\{z_1,z_1',\dots,z_\kappa,z_\kappa'\}\cup B_0\cup B_*`$, where $`B_0=\{b_1,\dots,b_h\}`$ and $`B_*`$ is the disjoint union of sets $`D_i^1,D_i^2`$ for $`i\in\mathbb Z_M`$, each of size $`L`$.

For $`i\in\mathbb Z_M`$ let $`T_i`$ be the union of $`D^1_j\cup D^2_j`$ over $`j=i,i+1,\dots,i+\kappa-1`$. So every vertex of $`B_*`$ lies in exactly $`\kappa`$ of the sets $`T_1,\dots,T_M`$. Further let $`R^1_i`$ and $`R^2_i`$ be the unions of the sets $`D^1_j`$ and $`D^2_j`$ over the other $`M-\kappa`$ indices $`j`$.

The edges inside $`A`$ and inside $`B`$ are the edges $`s_is_i'`$, $`pa_i`$ and $`z_jz_j'`$. The edges between $`A`$ and $`B`$ are the following.

- All vertices of $`A_*`$ are joined to all of $`B`$.
- For $`1\le i\le N`$, $`s_i`$ is joined to $`T_i\cup R_i^1`$ and $`s_i'`$ to $`T_i\cup R_i^2`$.
- $`p`$ is joined to $`T_M\cup R_M^1`$, and all vertices of $`A_0`$ are joined to $`T_M\cup R_M^2`$.
- All vertices of $`B_0`$ are joined to $`p`$ and to $`s_i,s_i'`$ for $`1\le i\le\kappa`$. (Note that $`\kappa\le N`$.)
- $`a_i`$ is joined to $`b_i`$ for $`1\le i\le h`$.

**Degrees.** Each vertex of $`B`$ is adjacent to all $`(M+\kappa)L`$ vertices of $`A_*`$. Vertices of $`A_*`$ have at least $`2ML\ge(M+\kappa)L`$ neighbours, and each other vertex of $`A`$ has at least $`2\kappa L+(M-\kappa)L=(M+\kappa)L`$ neighbours. The number of vertices is $`(3M+\kappa)L+2h+2N+2\kappa+1`$. So for fixed $`h`$ and $`L\to\infty`$ the ratio $`\delta(G)/|G|`$ is at least $`d^*-o(1)`$.

**$`G`$ contains no $`J`$, so it is $`H`$-free.** Let $`Y`$ be the set of all vertices $`s_i,s_i',p,z_j,z_j'`$. It has $`2N+1+2\kappa=t-2`$ elements. Suppose that $`G`$ contains $`J`$. Then $`U`$ has at least two vertices outside $`Y`$. For each of them, the edges $`f_1,\dots,f_k`$ form a matching of size $`k=\kappa+1`$ in its neighbourhood. We look at the edges in the neighbourhoods of the vertices $`u\notin Y`$.

- $`u\in A_*`$: the only edges in $`N(u)=B`$ are the $`\kappa`$ edges $`z_jz_j'`$. There is no matching of size $`k`$.
- $`u\in A_0`$: every edge in $`N(u)`$ contains $`p`$, since the other neighbours of $`u`$ are in $`B_0\cup B_*`$. As $`k\ge2`$, there is no matching of size $`k`$.
- $`u\in B_*`$: an edge in $`N(u)`$ is an edge $`s_is_i'`$ with $`u\in T_i`$, or an edge $`pa_i`$, and then $`u\in T_M`$. All edges of the second kind contain $`p`$. Since $`u`$ is in only $`\kappa`$ of the sets $`T_1,\dots,T_M`$, there is no matching of size $`k`$.
- $`u=b_i`$: the edges in $`N(u)`$ are $`s_js_j'`$ for $`1\le j\le\kappa`$ and $`pa_i`$. So the matching of size $`k`$ contains $`pa_i`$.

So the two vertices of $`U`$ are $`b_i`$ and $`b_j`$ with $`i\ne j`$, and both $`pa_i`$ and $`pa_j`$ are among the disjoint edges $`f_1,\dots,f_k`$. This is impossible.

**No bounded template.** Suppose that $`\delta_B(H)\lt d^*`$. Then there are $`\alpha\lt d^*`$ and a graph $`F`$ such that every maximal $`H`$-free graph with minimum degree at least $`\alpha`$ times its order is a blowup of $`F`$. Let $`h=t|F|^2`$, let $`L`$ be large, and let $`G^+`$ be a maximal $`H`$-free graph that contains $`G(L,h)`$ and has the same vertices. Then $`\delta(G^+)\ge\alpha|G^+|`$, so $`G^+`$ is a blowup of $`F`$.

By the pigeonhole principle there is a set $`I`$ of $`t`$ indices such that all $`a_i`$ with $`i\in I`$ are in the same class of the blowup, and all $`b_i`$ with $`i\in I`$ are in the same class. Since $`a_ib_i`$ is an edge, all $`a_i`$ are adjacent to all $`b_j`$ for $`i,j\in I`$. Now $`G^+`$ contains $`H`$:

- $`U=\{b_i:i\in I\}`$, and the edges $`f_j`$ are $`s_1s_1',\dots,s_\kappa s_\kappa'`$ and $`pa_i`$ for one $`i\in I`$. Let $`w\in U`$.
- $`N`$ disjoint triangles: $`s_is_i'`$ with a vertex of $`T_i`$ for $`\kappa\lt i\le N`$, and $`z_jz_j'`$ with a vertex of $`A_*`$ for $`1\le j\le\kappa`$.
- Each of these triangles has a vertex $`v`$ in $`A`$, namely $`s_i`$ or the vertex of $`A_*`$. There is a path $`w\,y\,z\,v`$ with $`y\in A_*`$ and $`z\in B_*\cap N(v)`$. Since $`L`$ is large, all these vertices can be chosen different.

This is a contradiction. So $`\delta_B(H)\ge d^*`$, and Theorem 1 is proved. $`\square`$

## Remarks

1. By Corollary 2 the set of all blowup thresholds is dense in $`[\frac25,\frac12]`$. This answers [Question 5.3 of Huang, Liu and Rong](https://arxiv.org/pdf/2607.03035#page=20) with yes, already for graphs of chromatic number 3.
2. The graph $`F`$ in the upper bound is $`H`$-free, and in the lower bound this is not used. So the result is the same if $`F`$ may be any graph, as in the [definition of Huang, Liu and Rong](https://arxiv.org/pdf/2607.03035#page=2).
3. Two ideas come from [Section 3 of Huang, Liu and Rong](https://arxiv.org/pdf/2607.03035#page=10), where the blowup threshold is shown to be non-monotone: the perfect matching between two small sets that no bounded template can reproduce, and the completion of $`G`$ to $`G'`$ in Step 4 by counting disjoint triangles.
