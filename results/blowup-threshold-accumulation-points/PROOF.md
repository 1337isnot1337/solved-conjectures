# The numbers (m−1)/m are accumulation points of the blowup thresholds

Graphs are finite and simple. A graph is $`H`$-free if it has no subgraph isomorphic to $`H`$, and it is *maximal* $`H`$-free if in addition every new edge on the same vertex set creates a copy of $`H`$. A *blowup* of $`F`$ arises when every vertex of $`F`$ is replaced by an independent set, possibly empty, and every edge by a complete bipartite graph. The [blowup threshold](https://arxiv.org/pdf/2610.39759#page=16) $`\delta_B(H)`$ is the infimum of all $`\alpha\ge0`$ for which there is an $`H`$-free graph $`F`$ such that every maximal $`H`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$ is a blowup of $`F`$. Let $`\Delta_B`$ be the set of all numbers $`\delta_B(H)`$ with $`\chi(H)\ge3`$. A number is an accumulation point of $`\Delta_B`$ if it is the limit of a sequence of pairwise distinct elements.

[Conjecture 4.7 of Huang and Liu](https://arxiv.org/pdf/2610.39759#page=17) says that $`\frac{m-1}m`$ is an accumulation point of $`\Delta_B`$ for every integer $`m\ge2`$.

**The graphs.** Let $`m,k\ge2`$ be integers. Put

```math
N=(m-1)(k-1),\qquad K=N+k=m(k-1)+1,\qquad t=2K+1 .
```

The graph $`H_{m,k}`$ consists of

- disjoint independent sets $`U_1,\dots,U_{m-1}`$ of size $`t`$ and disjoint edges $`f_1,\dots,f_k`$, with all edges between different sets $`U_i`$ and all edges between the sets $`U_i`$ and the ends of the $`f_j`$. Call this part $`J`$.
- $`N`$ disjoint copies $`Q_1,\dots,Q_N`$ of $`K_{m+1}`$, and for each $`i`$ an edge between one vertex of $`Q_i`$ and a fixed vertex $`w\in U_1`$.

This graph is connected and has chromatic number $`m+1\ge3`$. It contains $`K`$ disjoint copies of $`K_{m+1}`$: the graphs $`Q_i`$, and each $`f_j`$ with one vertex of each $`U_i`$.

**Theorem 1.** For all integers $`m,k\ge2`$,

```math
\frac{m-1}m-\frac1{m(2k-1)}\ \le\ \delta_B(H_{m,k})\ <\ \frac{m-1}m .
```

**Corollary 2.** Conjecture 4.7 is true.

*Proof.* Let $`m\ge2`$. For $`k\to\infty`$ the numbers $`\delta_B(H_{m,k})`$ converge to $`\frac{m-1}m`$ and are all smaller than $`\frac{m-1}m`$. So infinitely many of them are different, and a subsequence consists of pairwise distinct numbers. $`\square`$

Throughout, $`H=H_{m,k}`$.

## The upper bound

We show that there are $`\varepsilon>0`$ and $`C`$ such that every maximal $`H`$-free graph $`G`$ with $`\delta(G)\ge(\frac{m-1}m-\varepsilon)|G|`$ is a blowup of an $`H`$-free graph with at most $`C`$ vertices. This is enough: let $`F`$ be the disjoint union of all $`H`$-free graphs with at most $`C`$ vertices, up to isomorphism. It is $`H`$-free because $`H`$ is connected, and every such $`G`$ is a blowup of $`F`$. So $`\delta_B(H)\le\frac{m-1}m-\varepsilon`$.

A graph is a blowup of itself, so we may assume that $`n=|G|`$ is large. We use small positive constants that depend only on $`m`$ and $`k`$. They are chosen in the order $`\beta,\xi,\gamma,\varepsilon`$, and each is small enough in terms of the earlier ones.

**Step 1. The partition.** The graph $`G`$ is $`H`$-free, $`\chi(H)=m+1`$, and $`G`$ has at least $`\frac12(\frac{m-1}m-\varepsilon)n^2`$ edges. By the Erdős–Simonovits stability theorem there is a partition $`V(G)=V_1\cup\dots\cup V_m`$ with at most $`\gamma n^2`$ edges inside the parts. We take one with as few edges inside the parts as possible. Then every vertex has at most as many neighbours in its own part as in any other part. Let $`\Gamma`$ be the graph of all edges inside the parts, and $`\rho=\sqrt{\varepsilon+2\gamma}`$. We have

```math
\tfrac12\left(\tfrac{m-1}m-\varepsilon\right)n^2-\gamma n^2\ \le\ e(G)-e(\Gamma)\ \le\ \sum_{i\lt j}|V_i||V_j|=\tfrac12\Bigl(n^2-\sum_i|V_i|^2\Bigr)\ \le\ \tfrac{m-1}{2m}n^2 . \tag{1}
```

So $`\sum_i(|V_i|-\frac nm)^2=\sum_i|V_i|^2-\frac{n^2}m\le\rho^2n^2`$ and $`\bigl||V_i|-\frac nm\bigr|\le\rho n`$ for all $`i`$. Also by (1), at most $`\frac12\rho^2n^2`$ pairs of vertices from different parts are not adjacent.

Let $`T`$ be the set of vertices with at least $`\beta n`$ neighbours in their own part. Then $`|T|\le\frac{2\gamma}\beta n`$, and a vertex in $`T`$ has at least $`\beta n`$ neighbours in *every* part. A vertex outside $`T`$ has at most

```math
\left(1-\tfrac1m+\rho\right)n-\left(\tfrac{m-1}m-\varepsilon-\beta\right)n=(\rho+\varepsilon+\beta)n\le2\beta n
```

non-neighbours in the other parts. Call a vertex *good* if it is not in $`T`$ and has at most $`\xi n`$ non-neighbours in the other parts. All but at most $`\frac{2\gamma}\beta n+\frac{\rho^2}\xi n\le\xi n`$ vertices are good.

An *object* is a vertex of $`T`$ or an edge of $`\Gamma-T`$.

**Step 2. There are fewer than $`K`$ disjoint objects.** Suppose that $`o_1,\dots,o_K`$ are pairwise disjoint objects.

*Some $`k`$ of them share many neighbours.* Choose $`x_j\in V_j`$ uniformly at random for $`j=1,\dots,m`$, independently. For an object $`o`$ we define a random set $`D(o)\subseteq\{1,\dots,m\}`$.

- If $`o`$ is an edge inside $`V_r`$, then $`D(o)`$ consists of $`r`$ and all $`j\ne r`$ such that $`x_j`$ is not adjacent to both ends of $`o`$.
- If $`o=v\in T`$, then $`D(o)`$ consists of all $`j`$ such that $`x_j`$ is not adjacent to $`v`$.

In the first case the expectation of $`|D(o)|`$ is at most $`1+(m-1)\cdot\dfrac{4\beta n}{(\frac1m-\rho)n}\le1+5m^2\beta`$. In the second case it is

```math
m-\sum_j\frac{|N(v)\cap V_j|}{|V_j|}\ \le\ m-\frac{\frac{m-1}m-\varepsilon}{\frac1m+\rho}\ \le\ 1+m\varepsilon+m^2\rho\ \le\ 1+5m^2\beta .
```

Since $`\beta`$ is small, the expectation of $`\sum_i|D(o_i)|`$ is at most $`K+\frac12`$.

Suppose that for some outcome there is no $`r`$ such that at least $`k`$ of the objects have $`D(o_i)\subseteq\{r\}`$. Let $`n_0`$ be the number of objects with $`D(o_i)=\emptyset`$, and $`n_r`$ the number of objects with $`D(o_i)=\{r\}`$. Then $`n_0+n_r\le k-1`$ for all $`r`$, so $`mn_0+\sum_rn_r\le m(k-1)=K-1`$. All other objects have $`|D(o_i)|\ge2`$. Hence

```math
\sum_i|D(o_i)|\ \ge\ \sum_rn_r+2\Bigl(K-n_0-\sum_rn_r\Bigr)=2K-2n_0-\sum_rn_r\ \ge\ 2K-(K-1)=K+1 .
```

By Markov's inequality this happens with probability at most $`\dfrac{K+1/2}{K+1}`$. So with probability at least $`\dfrac1{2(K+1)}`$ there are an index $`r`$ and a set $`S`$ of $`k`$ objects with $`D(o)\subseteq\{r\}`$ for all $`o\in S`$. There are at most $`m2^K`$ pairs $`(r,S)`$. So for one fixed pair this has probability at least $`c=\dfrac1{2(K+1)m2^K}`$. In particular each edge in $`S`$ is an edge inside $`V_r`$. For $`j\ne r`$ let $`W_j`$ be the set of all vertices in $`V_j`$ that are adjacent to all vertices of the objects in $`S`$. Then $`|W_j|\ge c|V_j|\ge\dfrac c{2m}n`$.

The number $`c`$ depends only on $`m`$ and $`k`$, so $`\beta`$ and $`\xi`$ are small compared to $`c`$. We now build a copy of $`H`$ in $`G`$. All new vertices are good, they are not in any of the objects, and they are different from the vertices chosen before. This excludes at most $`\xi n+O(1)`$ vertices.

*The edges $`f_j`$.* We take the edges in $`S`$. For each vertex $`v\in S\cap T`$ we choose a neighbour $`q_v`$ of $`v`$ in $`V_r`$ and take the edge $`vq_v`$. This is possible since $`v`$ has at least $`\beta n`$ neighbours in $`V_r`$ and $`\xi`$ is small compared to $`\beta`$.

*The vertex $`w`$.* Fix an index $`s\ne r`$. We choose $`w\in W_s`$ adjacent to all $`q_v`$ and to both ends of all those edges among the objects not in $`S`$ that are not inside $`V_s`$. The vertices in question are not in $`T`$ and not in $`V_s`$. So each of them has at most $`2\beta n`$ non-neighbours in $`V_s`$, and these are at most $`4K\beta n<\frac12|W_s|`$ vertices altogether.

*The sets $`U_i`$.* We choose $`t`$ vertices in each $`W_j`$ with $`j\ne r`$, one after the other, with $`w`$ among those in $`W_s`$. Each new vertex has to be adjacent to all $`q_v`$ and to all vertices chosen before in other sets $`W_{j'}`$. These are boundedly many good vertices, and each excludes at most $`\xi n`$ vertices. So this is possible. The sets are $`U_1,\dots,U_{m-1}`$, where $`U_1\subseteq W_s`$. If we ignore edges inside the $`U_i`$, we have a copy of $`J`$.

*The graphs $`Q_i`$.* For each of the $`N`$ objects not in $`S`$ we find a $`K_{m+1}`$ that contains it and has a vertex adjacent to $`w`$. All candidate sets below have at least $`\beta n`$ elements, and each good vertex chosen before excludes at most $`\xi n`$ of them.

- For $`v\in T`$ choose a neighbour $`y_j`$ of $`v`$ in $`V_j`$ for each $`j=1,\dots,m`$, so that these $`m`$ vertices are pairwise adjacent and all except $`y_s`$ are adjacent to $`w`$. Since $`m\ge2`$, there is a $`y_j`$ with $`j\ne s`$.
- For an edge $`xx'`$ inside $`V_{r'}`$ choose a common neighbour $`y_j`$ of $`x`$ and $`x'`$ in $`V_j`$ for each $`j\ne r'`$, so that these $`m-1`$ vertices are pairwise adjacent and all except possibly $`y_s`$ are adjacent to $`w`$. If $`r'\ne s`$, then $`x`$ is adjacent to $`w`$. If $`r'=s`$, then every $`y_j`$ is adjacent to $`w`$.

Altogether this is a copy of $`H`$ in $`G`$, a contradiction.

**Step 3. $`G`$ is a bounded blowup.** Let $`G'`$ arise from $`G`$ by adding all missing edges between different parts and all missing edges with an end in $`T`$. A $`K_{m+1}`$ in $`G'`$ that avoids $`T`$ has two vertices in the same part, and these form an edge of $`\Gamma-T`$. So a family of disjoint copies of $`K_{m+1}`$ in $`G'`$ gives a family of equally many disjoint objects, and by Step 2 it has fewer than $`K`$ members. But $`H`$ contains $`K`$ disjoint copies of $`K_{m+1}`$. So $`G'`$ is $`H`$-free, and $`G'=G`$ since $`G`$ is maximal.

Let $`Z`$ be the set of all ends of a maximal matching in $`\Gamma-T`$. Then $`|T\cup Z|\le2K`$, and every edge of $`\Gamma-T`$ has an end in $`Z`$. A vertex $`v\in V_i\setminus(T\cup Z)`$ is adjacent to all of $`T`$, to all vertices in the other parts, and to some vertices of $`Z\cap V_i`$, and to nothing else. So two such vertices with the same neighbours in $`Z\cap V_i`$ are not adjacent and have the same neighbourhood in $`G`$. Hence $`G`$ is a blowup of an induced subgraph with at most $`C=2K+m2^{2K}`$ vertices. This subgraph is $`H`$-free. $`\square`$

## The lower bound

**The graph.** For positive integers $`L`$ and $`h`$ let $`G=G(L,h)`$ have the vertex set $`V_1\cup\dots\cup V_m`$ with the following parts.

- $`V_1=P\cup A_0\cup A_*`$ with $`P=\{x_1,x_1',\dots,x_{k-1},x_{k-1}',p\}`$ and $`A_0=\{a_1,\dots,a_h\}`$.
- $`V_2=E_2\cup B_0\cup B_*`$ with $`B_0=\{b_1,\dots,b_h\}`$. The set $`B_*`$ is the disjoint union of $`2k-1`$ sets $`B^y`$ of size $`L`$, one for each $`y\in P`$.
- $`V_r=E_r\cup V_r^*`$ for $`3\le r\le m`$.
- $`E_r=\{z_{r,1},z_{r,1}',\dots,z_{r,k-1},z_{r,k-1}'\}`$ for $`2\le r\le m`$.
- $`A_*`$, $`B_*`$ and all $`V_r^*`$ have $`(2k-1)L`$ elements.

The edges inside the parts are $`x_jx_j'`$, $`pa_i`$ and $`z_{r,j}z_{r,j}'`$. Two vertices in different parts are adjacent, with these exceptions:

- a vertex $`y\in P`$ is not adjacent to the vertices of $`B^y`$,
- vertices of $`A_0`$ are not adjacent to vertices of $`E_2\cup\dots\cup E_m`$,
- $`a_i`$ is not adjacent to $`b_j`$ for $`i\ne j`$.

**Degrees.** The number of vertices is $`m(2k-1)L+2h+2K-1`$. Each vertex of $`P`$ has at least $`(m-1)(2k-1)L-L`$ neighbours, and all other vertices have at least $`(m-1)(2k-1)L`$. So for fixed $`h`$ and $`L\to\infty`$ the ratio $`\delta(G)/|G|`$ is at least $`d_*-o(1)`$, where

```math
d_*=\frac{(m-1)(2k-1)-1}{m(2k-1)}=\frac{m-1}m-\frac1{m(2k-1)} .
```

**$`G`$ contains no $`J`$, so it is $`H`$-free.** Let $`Y=P\cup E_2\cup\dots\cup E_m`$. This set has $`2k-1+2(m-1)(k-1)=2K-1=t-2`$ elements. A vertex of $`V_i\setminus Y`$ has no neighbours in $`V_i\setminus Y`$, and a vertex of $`V_i`$ other than $`p`$ has no neighbours in $`V_i\setminus Y`$ either. We call this fact (2).

Suppose that $`G`$ contains $`J`$. Let $`U_i^\circ=U_i\setminus Y`$, so $`|U_i^\circ|\ge2`$. By (2), no part $`V_r`$ contains vertices of two of the sets $`U_1^\circ,\dots,U_{m-1}^\circ`$, since vertices of different $`U_i`$ are adjacent. Moreover, a vertex $`x\ne p`$ of an edge $`f_j`$ is adjacent to all vertices of all $`U_i^\circ`$. So by (2) its part contains no vertex of any $`U_i^\circ`$. There is such an $`x`$. Therefore the $`m-1`$ sets $`U_i^\circ`$ meet at most $`m-1`$ parts, and each of them lies in one part, a different one for each $`i`$. The remaining part $`V_r`$ contains all vertices of the edges $`f_j`$ except possibly $`p`$.

*Suppose that $`p`$ is in none of the $`f_j`$.* Then $`f_1,\dots,f_k`$ are disjoint edges inside $`V_r`$ that avoid $`p`$. There are only $`k-1`$ such edges, a contradiction.

*Suppose that $`f_1=pq`$.* Then $`f_2,\dots,f_k`$ are the $`k-1`$ edges inside $`V_r`$ that avoid $`p`$.

- If $`r=1`$, these are the edges $`x_jx_j'`$, and $`q`$ is a neighbour of $`p`$ in $`V_1`$, so $`q=a_i`$ for some $`i`$. One of the sets $`U_j^\circ`$ lies in $`V_2`$. Its vertices are adjacent to all of $`P`$, so they are in $`B_0`$. They are adjacent to $`a_i`$, so they are equal to $`b_i`$. But the set has at least two vertices, a contradiction.
- If $`r\ge2`$, these are the edges $`z_{r,j}z_{r,j}'`$. One of the sets $`U_j^\circ`$ lies in $`V_1`$. Its vertices are adjacent to $`p`$, so they are in $`A_0`$. But vertices of $`A_0`$ are not adjacent to $`z_{r,1}`$, a contradiction.

**No bounded template.** Suppose that $`\delta_B(H)\lt d_*`$. Then there are $`\alpha\lt d_*`$ and a graph $`F`$ such that every maximal $`H`$-free graph with minimum degree at least $`\alpha`$ times its order is a blowup of $`F`$. Let $`h=t|F|^2`$, let $`L`$ be large, and let $`G^+`$ be a maximal $`H`$-free graph that contains $`G(L,h)`$ and has the same vertices. Then $`\delta(G^+)\ge\alpha|G^+|`$, so $`G^+`$ is a blowup of $`F`$.

By the pigeonhole principle there is a set $`I`$ of $`t`$ indices such that all $`a_i`$ with $`i\in I`$ are in the same class of the blowup, and all $`b_i`$ with $`i\in I`$ are in the same class. Since $`a_ib_i`$ is an edge, all $`a_i`$ are adjacent to all $`b_j`$ for $`i,j\in I`$. Now $`G^+`$ contains $`H`$:

- The edges $`f_j`$ are $`x_1x_1',\dots,x_{k-1}x_{k-1}'`$ and $`pa_i`$ for one $`i\in I`$. Let $`U_1=\{b_i:i\in I\}`$, and let $`U_2,\dots,U_{m-1}`$ be subsets of $`V_3^*,\dots,V_m^*`$. Let $`w\in U_1`$.
- The $`(m-1)(k-1)=N`$ edges $`z_{r,j}z_{r,j}'`$ with $`2\le r\le m`$ are extended to disjoint copies of $`K_{m+1}`$, each by one vertex from each of the sets $`A_*,B_*,V_3^*,\dots,V_m^*`$ except the one in $`V_r`$. The vertex in $`A_*`$ is adjacent to $`w`$.

This is a contradiction. So $`\delta_B(H)\ge d_*`$, and Theorem 1 is proved. $`\square`$

## Remarks

1. For $`m=2`$ much more is true: every rational number in $`[\frac25,\frac12)`$ is a blowup threshold. The proof is in a separate note on Conjecture 4.8 of the same survey. The present proof is independent of it.
2. The graph $`F`$ in the upper bound is $`H`$-free, and in the lower bound this is not used. So the result is the same if $`F`$ may be any graph, as in the [definition of Huang, Liu and Rong](https://arxiv.org/pdf/2607.03035#page=2).
3. Two ideas come from [Section 3 of Huang, Liu and Rong](https://arxiv.org/pdf/2607.03035#page=10), where the blowup threshold is shown to be non-monotone: the perfect matching between two small sets that no bounded template can reproduce, and the completion of $`G`$ to $`G'`$ in Step 3 by counting disjoint triangles. Their graph is $`J`$ with $`m=k=2`$ and two vertices in $`U_1`$, together with one disjoint triangle.
