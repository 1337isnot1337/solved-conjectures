# Bounded-degree universal graphs and the number of balls

Claude and Cinna Davis · 27 December 2026

Graphs are simple and finite or countably infinite. For a vertex $`v`$ of a graph $`G`$ let $`B_G(v,r)`$ be the subgraph induced by the vertices at distance at most $`r`$ from $`v`$, with root $`v`$. For a class $`\mathcal G`$ let $`\beta_{\mathcal G}(r)`$ be the number of isomorphism types of the rooted graphs $`B_G(v,r)`$ with $`G\in\mathcal G`$ and $`v\in V(G)`$. A *host* for $`\mathcal G`$ is a countable graph that contains every member of $`\mathcal G`$ as a subgraph.

**Question** (Lehner, [Problem 35.3](https://dimag.ibs.re.kr/home/cook/wp-content/uploads/sites/14/2026/09/Open_Problems_Matrix_IBS_2023-tinyupdate2026.pdf#page=26)). A class is *small* if its number of non-isomorphic balls of radius $`r`$ is bounded above by some exponential function of $`r`$. Is there a small class of graphs of maximum degree at most 3 that has no host of finite maximum degree?

**Theorem 1.** Let $`C\ge1`$ and let $`\mathcal G`$ be a class of locally finite graphs with $`\beta_{\mathcal G}(r)\le C^r`$ for all $`r\ge1`$. Then $`\mathcal G`$ has a host of finite maximum degree, and the host contains every member as an induced subgraph. If all members have maximum degree at most $`d`$, the host can be chosen with maximum degree at most $`d(1+\lceil4C\rceil)`$.

So the answer is **no**. An exponential bound is also the best possible condition of this kind.

**Theorem 2.** Let $`f:\mathbb N\to\mathbb N`$ be nondecreasing with $`f(r)\ge2^r`$ and $`\limsup_{r\to\infty}f(r)^{1/r}=\infty`$. Then there is a class $`\mathcal G`$ of connected graphs of maximum degree 3 with $`\beta_{\mathcal G}(r)\le f(r)`$ for all large $`r`$ that has no host of finite maximum degree.

**Corollary.** Let $`f`$ be nondecreasing with $`f(r)\ge2^r`$. Every class of graphs of maximum degree at most 3 with $`\beta(r)\le f(r)`$ for all large $`r`$ has a host of finite maximum degree if and only if $`f(r)\le C^r`$ for some $`C`$ and all $`r\ge1`$.

*Two conventions.* Counting balls without their roots changes nothing. A ball of radius $`r`$ in a graph of maximum degree 3 has at most $`3\cdot2^r`$ vertices, so the two counts differ by at most this factor, and the unrooted count is the smaller one. If one asked instead for a bound of the form $`\exp(O(2^r))`$, which is exponential in the largest possible size of a ball, the answer would be yes by Theorem 2.

## 1. Exponentially many balls: proof of Theorem 1

There are finitely many types of balls of radius 1, and each is finite. So the members of $`\mathcal G`$ have maximum degree at most some finite $`d`$.

**The tree of balls.** Let $`\mathcal T`$ be the tree whose nodes at level $`r\ge0`$ are the types counted by $`\beta_{\mathcal G}(r)`$. For each node $`x`$ fix a representative $`B_x`$ with root $`o_x`$. The parent $`x^-`$ of a node $`x`$ at level $`r\ge1`$ is the type of the ball of radius $`r-1`$ around $`o_x`$ in $`B_x`$. Fix a rooted isomorphism $`\iota_x`$ from $`B_{x^-}`$ to that ball. Every node has a child, and level $`r`$ has at most $`C^r`$ nodes for $`r\ge1`$ and one node for $`r=0`$.

**Weights.** Put $`m=\lceil4C\rceil`$. For a node $`x`$ at level $`|x|`$ let

```math
\lambda(x)=\sum_{y}\Big(\frac2m\Big)^{|y|-|x|},
```

where $`y`$ runs over $`x`$ and all its descendants. At the root $`o`$ we get $`\lambda(o)\le1+\sum_{r\ge1}(2C/m)^r\le2`$, so all weights are finite. Clearly $`\lambda(x)\ge1`$, and

```math
\lambda(x)=1+\frac2m\sum_{z\text{ child of }x}\lambda(z).\tag{1}
```

**Codes.** Let $`S_r=\{1,2\}\times\{1,\dots,m\}^r`$. The parent of a string in $`S_{r+1}`$ is obtained by deleting its last entry, so each string has $`m`$ children. We define maps $`\varphi`$ from $`S_r`$ to level $`r`$ of $`\mathcal T`$ such that $`\varphi`$ sends the parent of $`s`$ to the parent of $`\varphi(s)`$ and

```math
|\varphi^{-1}(x)|\ge\lambda(x)\quad\text{for every node }x.\tag{2}
```

For $`r=0`$ both strings go to $`o`$, and $`2\ge\lambda(o)`$. Suppose $`\varphi`$ is defined on $`S_r`$, and let $`q=|\varphi^{-1}(x)|`$ for a node $`x`$ at level $`r`$. The $`q`$ strings above $`x`$ have $`mq`$ children. By (1) and (2),

```math
\sum_{z\text{ child of }x}\lceil\lambda(z)\rceil\le\sum_z2\lambda(z)=m(\lambda(x)-1)\lt mq.
```

So these $`mq`$ strings can be mapped to the children of $`x`$ such that each child $`z`$ is hit at least $`\lceil\lambda(z)\rceil`$ times. This gives $`\varphi`$ on $`S_{r+1}`$.

**The host.** The vertices of $`H`$ are the pairs $`(s,w)`$ with $`s\in S_r`$ for some $`r\ge0`$ and $`w`$ a vertex of $`B_{\varphi(s)}`$ at distance exactly $`r`$ from the root. There are two kinds of edges.

- $`(s,w)`$ and $`(s,w')`$ are adjacent when $`ww'`$ is an edge of $`B_{\varphi(s)}`$.
- If $`s^-`$ is the parent of $`s`$ and $`x=\varphi(s)`$, then $`(s,w)`$ and $`(s^-,w')`$ are adjacent when $`w`$ and $`\iota_x(w')`$ are adjacent in $`B_x`$.

The graph $`H`$ is countable. The neighbours of $`(s,w)`$ with first coordinate $`s`$ or $`s^-`$ correspond to distinct neighbours of $`w`$ in $`B_{\varphi(s)}`$, so there are at most $`d`$ of them. For each of the $`m`$ children of $`s`$ there are at most $`d`$ more. So $`H`$ has maximum degree at most $`d(1+m)`$.

**Embedding.** Let $`G`$ be a connected member of $`\mathcal G`$, or a component of a member. Fix $`v\in V(G)`$ and let $`x_r`$ be the type of $`B_G(v,r)`$. The strings $`s`$ with $`\varphi(s)=x_{|s|}`$ are closed under taking parents. By (2) there are such strings on every level, and only finitely many on each. By König's lemma there is an infinite sequence $`s_0,s_1,\dots`$ in which $`s_r`$ is the parent of $`s_{r+1}`$ and $`\varphi(s_r)=x_r`$.

Let $`G'`$ be the union of the increasing sequence $`B_{x_0}\to B_{x_1}\to\cdots`$ under the maps $`\iota_{x_r}`$. Its ball of radius $`r`$ around the root is $`B_{x_r}\cong B_G(v,r)`$. Two connected locally finite rooted graphs whose balls of every radius are isomorphic are isomorphic, again by König's lemma. So $`G'\cong G`$.

Send a vertex of $`G'`$ at distance $`r`$ from the root to $`(s_r,w)`$, where $`w`$ is the corresponding vertex of $`B_{x_r}`$. This map is injective. Vertices of $`G'`$ whose distances to the root differ by at least 2 are not adjacent, and neither are their images. In the other cases adjacency in $`G'`$ and in $`H`$ are both read off from the same ball $`B_{x_r}`$, where $`r`$ is the larger distance. So the map is an isomorphism onto an induced subgraph.

A member of $`\mathcal G`$ has countably many components. The disjoint union of countably many copies of $`H`$ therefore contains every member as an induced subgraph. ∎

## 2. Graphs that do not fit into one small graph

Let $`T_h`$ be the rooted binary tree of depth $`h`$ in which every vertex at distance less than $`h`$ from the root $`t`$ has two children. It has $`n=2^h`$ leaves and $`2n-1`$ vertices. For a matching $`F`$ on the leaves let $`T_h+F`$ be the graph with the edges of $`F`$ added. Its maximum degree is at most 3. Call $`F`$ *good* if $`T_h+F`$ has no cycle of length at most $`h/2`$. Let $`\mathcal F_h`$ be the set of good perfect matchings. Logarithms have base 2.

**Lemma 3.** $`|\mathcal F_h|\ge n^{n/5}`$ for all large $`h`$.

*Proof.* In a graph of maximum degree 3 at most $`3\cdot2^{h/2}=3\sqrt n`$ vertices are at distance at most $`h/2`$ from a given vertex.

*Many partial matchings.* Fix an order of the leaves and start with $`F=\emptyset`$, which is good. While more than $`n^{3/4}`$ leaves are unmatched, let $`a`$ be the first unmatched leaf, choose an unmatched leaf $`b`$ at distance more than $`h/2`$ from $`a`$ in $`T_h+F`$, and add $`ab`$ to $`F`$. A new cycle consists of $`ab`$ and a path from $`a`$ to $`b`$, so $`F`$ stays good. If $`U`$ leaves are unmatched, there are at least $`U-3\sqrt n\ge U/2`$ choices for $`b`$. While $`U\ge n/2`$, this is at least $`n/4`$, and there are at least $`n/4`$ such steps. The final matching determines all choices, because the first unmatched leaf and its partner can be read off in each step. So at least $`(n/4)^{n/4}`$ different matchings arise. They all have the same number $`u\le n^{3/4}`$ of unmatched leaves, and $`u`$ is even.

*Completion.* Let $`F`$ be a good matching with at most $`n^{3/4}`$ unmatched leaves, among them $`a\ne b`$. At most $`6\sqrt n`$ leaves are at distance at most $`h/2`$ from $`a`$ or $`b`$ in $`T_h+F`$. Since $`6\sqrt n\lt|F|`$, some edge $`xy\in F`$ has both ends at distance more than $`h/2`$ from $`a`$ and from $`b`$. Let $`F'=(F\setminus\{xy\})\cup\{ax,by\}`$. We show that $`F'`$ is good. Consider a cycle $`Z`$ in $`T_h+F'`$.

- If $`Z`$ uses neither new edge, it is a cycle in $`T_h+F`$.
- If $`Z`$ uses only $`ax`$, the rest is a path from $`x`$ to $`a`$ in $`T_h+F`$, which is longer than $`h/2`$. The same holds for $`by`$.
- If $`Z`$ uses both, removing them leaves two paths in $`T_h+F-xy`$. One of them starts at $`x`$ and ends at $`b`$ or at $`y`$. In the first case it is longer than $`h/2`$. In the second case it forms a cycle of $`T_h+F`$ together with $`xy`$, so it is longer than $`h/2-1`$, and $`Z`$ has at least two more edges.

Choose $`a,b,x,y`$ by a fixed rule. The matching $`F`$ can be recovered from $`F'`$ and the pair $`(a,b)`$, since $`x`$ and $`y`$ are the partners of $`a`$ and $`b`$. So at most $`n^2`$ matchings lead to the same $`F'`$. After $`u/2`$ such steps the matching is perfect. Hence

```math
|\mathcal F_h|\ge(n/4)^{n/4}\,n^{-u}\ge(n/4)^{n/4}\,n^{-n^{3/4}}\ge n^{n/5}
```

for large $`h`$. ∎

**Lemma 4.** Let $`D\ge1`$ be an integer. For all large $`h`$, with $`M=(D+1)^{2h}`$, there are $`F_1,\dots,F_M\in\mathcal F_h`$ such that no graph with at most $`M`$ vertices and maximum degree at most $`D`$ contains all the graphs $`T_h+F_1,\dots,T_h+F_M`$.

*Proof.* Let $`Q`$ be a graph on $`\{1,\dots,M\}`$ of maximum degree at most $`D`$. We bound the number of $`F\in\mathcal F_h`$ for which $`Q`$ contains $`T_h+F`$. An embedding of $`T_h`$ in $`Q`$ is determined by the image of the root and, for every other vertex, a neighbour of the image of its parent. So there are at most $`MD^{2n-2}`$ of them. Given the embedding of $`T_h`$, the partner of a leaf $`\ell`$ is mapped to a neighbour of the image of $`\ell`$, and it is determined by this neighbour. So at most $`D^n`$ matchings $`F`$ fit. In total at most $`MD^{3n}`$ matchings are possible.

There are at most $`(M+1)^{DM}`$ graphs $`Q`$, since each is given by a list of at most $`D`$ neighbours for each vertex. Choose $`F_1,\dots,F_M`$ independently and uniformly from $`\mathcal F_h`$. By Lemma 3 the probability that some $`Q`$ contains all $`T_h+F_j`$ is at most

```math
(M+1)^{DM}\big(MD^{3n}n^{-n/5}\big)^M=\big((M+1)^D\,M\,D^{3n}\,n^{-n/5}\big)^M .
```

The logarithm of the last bracket is at most $`(D+1)(2h\log(D+1)+1)+3n\log D-nh/5`$. It tends to $`-\infty`$ as $`h\to\infty`$ with $`D`$ fixed. So a suitable choice exists for all large $`h`$. A graph with fewer than $`M`$ vertices is contained in one with exactly $`M`$ vertices and the same maximum degree. ∎

## 3. Slightly more balls: proof of Theorem 2

**Parameters.** Since $`\limsup f(r)^{1/r}=\infty`$, we can choose $`24\le r_1\lt r_2\lt\cdots`$ one after the other such that $`r_{i+1}\ge2r_i+1`$,

```math
f(r_i)\ge(i+1)^{80r_i},\tag{3}
```

and Lemma 4 applies with $`D=i`$ and $`h=h_i:=4(r_i+1)`$. Then $`h_{i+1}\ge2h_i`$ and $`i\le h_i`$. Put $`M_i=(i+1)^{2h_i}`$. For $`1\le j\le M_i`$ let $`A_{i,j}`$ be the graph $`T_{h_i}+F_j`$ from Lemma 4, with root $`t_i`$. Let $`X=\prod_{i\ge1}\{1,\dots,M_i\}`$.

**The class.** For $`x\in X`$ take a one-way infinite path $`p_1p_2p_3\cdots`$ and disjoint copies of $`A_{i,x_i}`$ for $`i\ge1`$, and join $`p_i`$ to $`t_i`$ for each $`i`$. The result $`G_x`$ is connected and has maximum degree 3. Let $`\mathcal G=\{G_x:x\in X\}`$.

**There is no host.** Suppose a countable graph $`H`$ of finite maximum degree $`D`$ contains every $`G_x`$. For $`v\in V(H)`$ let $`S(v)`$ be the set of $`x\in X`$ for which some embedding of $`G_x`$ in $`H`$ sends $`p_1`$ to $`v`$. Give $`X`$ the product topology, which is compact and metrizable.

The set $`S(v)`$ is closed. Let $`x^{(1)},x^{(2)},\ldots\in S(v)`$ converge to $`x`$, with embeddings $`\psi_1,\psi_2,\dots`$. For each $`R`$ the ball of radius $`R`$ around $`p_1`$ depends only on $`x_1,\dots,x_R`$, so it is the same in $`G_x`$ and in $`G_{x^{(l)}}`$ for all large $`l`$. The maps $`\psi_l`$ send this finite ball into the finite ball of radius $`R`$ around $`v`$ in $`H`$. A diagonal argument gives a subsequence that is eventually constant on every vertex of $`G_x`$. Its limit is an embedding of $`G_x`$ that sends $`p_1`$ to $`v`$.

The countably many closed sets $`S(v)`$ cover $`X`$. By Baire's theorem one of them contains a nonempty open set, hence all $`x`$ with some prescribed initial segment $`(x_1,\dots,x_k)`$. Choose $`i\gt k`$ with $`i\ge D`$. For every $`j\le M_i`$ there is $`x\in S(v)`$ with $`x_i=j`$. In $`G_x`$ every vertex of the copy of $`A_{i,j}`$ is at distance at most $`i+h_i\le2h_i`$ from $`p_1`$. So the ball $`Q`$ of radius $`2h_i`$ around $`v`$ in $`H`$ contains $`A_{i,j}`$, for every $`j\le M_i`$. But $`Q`$ has maximum degree at most $`D\le i`$ and at most $`(D+1)^{2h_i}\le M_i`$ vertices. This contradicts Lemma 4.

**The number of balls.** Let $`r\ge r_1`$ and let $`I`$ be the largest index with $`r_I\le r`$. For $`k\gt I`$ we have $`h_k/2=2(r_k+1)\gt2r+1`$, so $`A_{k,j}`$ has no cycle of length at most $`2r+1`$. Fix $`x\in X`$ and let $`Z`$ consist of $`p_1,\dots,p_I`$ and the vertices of the first $`I`$ copies $`A_{i,x_i}`$. The rest of $`G_x`$ is attached to $`Z`$ by the single edge $`p_Ip_{I+1}`$.

Every edge $`p_ip_{i+1}`$ and $`p_it_i`$ is a bridge, so each cycle of $`G_x`$ lies in one copy $`A_{k,x_k}`$. A ball of radius $`r`$ that contains a cycle contains one of length at most $`2r+1`$. So within a ball of radius $`r`$ the part outside $`Z`$ is a forest, and we can describe it step by step. Say that a vertex of $`A_{k,x_k}`$ at distance $`e`$ from $`t_k`$ has height $`h_k-e`$. For $`k\gt I`$ its neighbours are as follows.

- A vertex of height strictly between 0 and $`h_k`$ has one neighbour of height one larger and two of height one smaller.
- A leaf has one neighbour of height 1 and one of height 0, because the matching is perfect.
- The root $`t_k`$ has two neighbours of height $`h_k-1`$, and $`p_k`$.

Consider the ball of radius $`r`$ around a vertex $`u\notin Z`$. We claim that its type is determined by $`(x_1,\dots,x_I)`$ and one of at most $`(r+1)(r+2)`$ cases. Note that $`h_k\gt4r`$ for $`k\gt I`$. So whenever the ball enters $`A_{k,x_k}`$ through $`t_k`$, or $`u`$ itself lies there at distance less than $`r`$ from $`t_k`$, it does not reach the leaves.

- *$`u`$ lies in $`A_{k,x_k}`$ at distance at least $`r`$ from $`t_k`$.* The ball stays in $`A_{k,x_k}`$ and is a tree. By the rules above its type depends only on the height of $`u`$, and all heights at least $`r`$ give the same type. This gives at most $`r+1`$ cases.
- *$`u`$ lies in $`A_{k,x_k}`$ at distance $`e\lt r`$ from $`t_k`$.* The type is determined by $`e`$, by $`\min(k-I,r+1)`$ and by $`(x_1,\dots,x_I)`$. If $`k-I\ge r+1`$, the ball does not meet $`Z`$. This gives at most $`r(r+1)`$ cases.
- *$`u=p_k`$.* In the same way $`\min(k-I,r+1)`$ and $`(x_1,\dots,x_I)`$ determine the type. This gives at most $`r+1`$ cases.

If $`u\in Z`$, the type is determined by $`(x_1,\dots,x_I)`$ and $`u`$. We have $`|Z|=\sum_{i\le I}2^{h_i+1}\le2^{h_I+2}`$ and $`\prod_{i\le I}M_i\le(I+1)^{2(h_1+\cdots+h_I)}\le(I+1)^{4h_I}`$. Therefore

```math
\beta_{\mathcal G}(r)\le\big(2^{h_I+2}+(r+2)^2\big)(I+1)^{4h_I}\le4(r+2)^2(I+1)^{5h_I}\le4(r+2)^2(I+1)^{40r_I},
```

since $`5h_I=20(r_I+1)\le40r_I`$. On the other hand $`f(r)\ge2^r`$, and $`f(r)\ge f(r_I)\ge(I+1)^{80r_I}`$ by (3). The geometric mean of these two bounds gives $`f(r)\ge2^{r/2}(I+1)^{40r_I}`$. Finally $`4(r+2)^2\le2^{r/2}`$ for $`r\ge24`$. So $`\beta_{\mathcal G}(r)\le f(r)`$ for all $`r\ge r_1`$. ∎

*Proof of the Corollary.* Suppose $`f(r)\le C^r`$ and $`\beta(r)\le f(r)`$ for $`r\ge r_0`$. There are finitely many balls of radius less than $`r_0`$ and maximum degree at most 3, so $`\beta(r)\le C_1^r`$ for some $`C_1`$ and all $`r\ge1`$, and Theorem 1 applies. If no such $`C`$ exists, then $`\limsup f(r)^{1/r}=\infty`$ and Theorem 2 applies. ∎

## Remarks

**Relation to earlier work.** [Lehner, Theorem 1.2](https://arxiv.org/pdf/2205.12824#page=2) proved that the class of all graphs of maximum degree 3 has no host of finite maximum degree. He counts the subgraphs of a single ball of the host. That count cannot exclude a class with at most $`c^{2^r}`$ balls. Lemma 4 takes a union bound over all possible balls of the host instead. Union bounds over all hosts also appear in the finite theory of adjacency labels, for example in [Hatami and Hatami](https://arxiv.org/abs/2111.13198). [Bonnet, Duron, Sylvester, Zamaraev and Zhukovskii](https://arxiv.org/abs/2307.11225) found for every $`s`$ a monotone class with at most $`c^n`$ graphs on $`n`$ vertices, where $`c`$ depends on $`s`$, that has no universal graphs of order $`n^s`$. Those hosts are finite and their degrees are not bounded.

**Several hosts and weaker maps.** The proof of Theorem 2 gives more. If $`H_1,H_2,\dots`$ are countable graphs, each of finite maximum degree, then some $`G_x`$ is contained in none of them. To see this, cover $`X`$ by the closed sets $`S_l(v)`$ of those $`x`$ for which an embedding of $`G_x`$ in $`H_l`$ sends $`p_1`$ to $`v`$. There are again countably many sets, and the rest of the proof uses a single $`H_l`$.

[Petrunin, Theorem 15](https://arxiv.org/pdf/2402.16195v2#page=8) extended Lehner's theorem to maps between vertex sets that, for some constant $`K`$, take each value at most $`K`$ times and send adjacent vertices to vertices at distance at most $`K`$. Theorem 2 also holds for these maps, even if $`K`$ may depend on the member of $`\mathcal G`$. Let $`H^{(K)}`$ be the graph on $`V(H)\times\{1,\dots,K\}`$ in which distinct vertices $`(h,a)`$ and $`(h',a')`$ are adjacent when $`h`$ and $`h'`$ are at distance at most $`K`$. If $`G`$ has such a map to $`H`$, then $`H^{(K)}`$ contains $`G`$. If $`H`$ has finite maximum degree, so does $`H^{(K)}`$. Apply the previous paragraph to $`H^{(1)},H^{(2)},\dots`$.

**The bound is sufficient, not necessary.** Trees of maximum degree 3 have more than exponentially many balls of radius $`r`$, but the 3-regular tree is a host for all of them. [Shalunov](https://github.com/shalunov/math/blob/dcef74e6c6023c21e3714eb97601885e48733bd0/invariants-and-universality/Source/planar-bounded-hosts.tex) constructed hosts for planar graphs of bounded degree.

**Good radii are not enough.** Theorem 2 only needs $`f`$ to be large on a sparse set of radii. So an exponential bound for infinitely many $`r`$ does not guarantee a host.
