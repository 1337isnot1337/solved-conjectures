# Proof that a graph of minimum codegree k is rigid in dimension linear in k

## 1. Result

All graphs are finite and simple. The *codegree* of two different vertices is the number of their common neighbours, and $`\delta_2(G)`$ is the smallest codegree of a pair of vertices of $`G`$. A graph is $`d`$-*rigid* if its generic frameworks in $`\mathbb R^d`$ are rigid. Every graph is 0-rigid.

**Theorem 1.** Let $`d\ge1`$ and let $`G`$ be a graph on $`n\ge d^3`$ vertices with $`\delta_2(G)\ge d`$. Then $`G`$ is $`d`$-rigid.

**Theorem 2.** For all $`k\ge1`$ every graph $`G`$ with $`\delta_2(G)\ge k`$ is $`\lfloor\frac k{16}\rfloor`$-rigid.

Theorem 2 answers a question of [Krivelevich, Lew and Michaeli, Section 8.3](https://arxiv.org/pdf/2602.23713v1#page=20): "Is there an absolute constant $`c\gt0`$, such that for every $`k\ge1`$, every graph $`G`$ with minimum codegree at least $`k`$ is $`\lfloor ck\rfloor`$-rigid?" They had proved this for large $`n`$ if $`k\ge65\log n`$.

**Sharpness.** The dimension in Theorem 1 is best possible for all $`d`$ and $`n\ge d+4`$. Take two complete graphs with at least $`d+2`$ vertices each that share exactly $`d`$ vertices and have $`n`$ vertices together. Their union has $`\delta_2=d`$. It is not $`(d+1)`$-connected, so it is not $`(d+1)`$-rigid. Section 5 shows that Theorem 1 needs some condition on $`n`$, and that the constant $`\frac1{16}`$ in Theorem 2 cannot be replaced by a number larger than $`\frac{27}{32}`$.

**Corollary 3.** If $`n\ge(d+1)^3`$ and $`\delta_2(G)\ge d+1`$, then $`G`$ is globally $`d`$-rigid. The bound $`d+1`$ on the codegree is best possible for all $`n\ge d+4`$.

*Proof.* The graph is $`(d+1)`$-rigid by Theorem 1, and $`(d+1)`$-rigid graphs are globally $`d`$-rigid by a theorem of [Jordán](https://web.cs.elte.hu/egres/tr/egres-17-01.pdf). For the second claim take the union of two complete graphs from above. A globally $`d`$-rigid graph on at least $`d+2`$ vertices is $`(d+1)`$-connected. ∎

*Idea of the proof.* Villányi proved that $`d(d+1)`$-connected graphs are $`d`$-rigid. His argument adds the vertices in a random order and shows that the average rank increase is at least $`d`$ if every degree is at least $`d(d+1)`$. The codegree condition alone allows smaller degrees. We show that this cannot happen for large $`n`$. If a vertex $`x`$ has few neighbours, then all other vertices are attached to the small set $`N(x)`$. Each vertex that is not a neighbour of $`x`$ increases the rank by more than $`d`$, so there are not many of them.

## 2. Facts on the rigidity matroid

Let $`r`$ be the rank function of the generic $`d`$-dimensional rigidity matroid on the pairs of a vertex set. For $`n\ge d+1`$ a graph on $`n`$ vertices is $`d`$-rigid if and only if its rank is $`dn-\binom{d+1}2`$, and otherwise its rank is smaller. A graph $`G`$ is *closed* if no edge can be added without increasing the rank. An induced subgraph of a closed graph that is $`d`$-rigid is complete.

- (F1) Let $`v`$ be a new vertex that is joined to $`s`$ vertices of a graph $`H`$. Then the rank increases by at least $`\min(s,d)`$ (0-extension).
- (F2) Let $`H`$ be an induced subgraph of a closed graph $`G`$, and let $`v`$ be a vertex of $`G`$ outside $`H`$. If $`v`$ has at least $`d+1`$ neighbours in $`H`$ and two of them are not adjacent in $`G`$, then adding $`v`$ and its edges to $`H`$ increases the rank by at least $`d+1`$.
- (F3) Let $`G`$ be closed, let $`K`$ be a clique of $`G`$ with at least $`d`$ vertices, and let $`v\notin K`$ have at least $`d`$ neighbours in $`K`$. Then $`v`$ is adjacent to all vertices of $`K`$.

For (F2) let $`a,b`$ be the two neighbours. Since $`G`$ is closed, the pair $`ab`$ increases the rank of $`G`$, and so it increases the rank of $`H`$. Take a basis $`B`$ of $`H`$. Then $`B+ab`$ is independent. Removing $`ab`$ and joining $`v`$ to $`a`$, $`b`$ and $`d-1`$ other neighbours is a 1-extension, which preserves independence. For (F3), the graph induced on $`K\cup\{v\}`$ is $`d`$-rigid by (F1).

**Theorem 4** ([Villányi, Lemmas 3.1 and 3.2](https://arxiv.org/pdf/2312.02028v1#page=5)). Let $`d\ge2`$ and let $`G`$ be a closed graph on $`n`$ vertices such that for each vertex $`v`$

1. $`\deg(v)\ge d(d+1)`$,
2. $`N(v)`$ is not a clique,
3. any two different maximal cliques of the graph induced on $`N(v)`$ share at most $`d-2`$ vertices.

Then $`r(G)\ge dn`$.

For $`n\ge d+1`$ this is impossible, because $`r(G)\le dn-\binom{d+1}2`$. So a closed graph with $`n\ge d+1`$ vertices violates at least one of the three conditions.

## 3. Proof of Theorem 1

For $`d=1`$ every two vertices have a common neighbour, so $`G`$ is connected, and this is 1-rigidity. Let $`d\ge2`$ and suppose that $`G`$ is not $`d`$-rigid. We may replace $`G`$ by its closure, because this does not decrease $`\delta_2`$. So $`G`$ is closed and not complete.

**Step 1.** *All degrees are at least $`d+1`$.* A vertex $`v`$ has a neighbour $`a`$, because $`\delta_2(G)\ge1`$. The common neighbours of $`v`$ and $`a`$ are at least $`d`$ further neighbours of $`v`$.

**Step 2.** *If $`x`$ and $`y`$ are different and not adjacent, then $`N(x)\cap N(y)`$ is not a clique.* Suppose that $`S=N(x)\cap N(y)`$ is a clique. Then $`S\cup\{x\}`$ is a clique with at least $`d+1`$ vertices, and $`y`$ has at least $`d`$ neighbours in it. By (F3) the vertices $`x`$ and $`y`$ are adjacent, a contradiction.

**Step 3.** *All degrees are at least $`d(d+1)`$.* Let $`x`$ be a vertex, $`A=N(x)`$, $`D=|A|`$ and $`Y=V\setminus(A\cup\{x\})`$. We add the vertices in the following order. First comes $`x`$, then the vertices of $`A`$ in a uniformly random order, and then the vertices of $`Y`$ in a fixed order that we choose below.

*The vertices of $`A`$.* The graph induced on $`A`$ has minimum degree at least $`d`$, because the neighbours of $`a\in A`$ inside $`A`$ are the common neighbours of $`a`$ and $`x`$. Let $`D_a\ge d`$ be the degree of $`a`$ in this graph. The number $`U`$ of neighbours of $`a`$ in $`A`$ that come before $`a`$ is uniformly distributed on $`\{0,\dots,D_a\}`$, and $`x`$ is one more neighbour. By (F1) the expected rank increase at $`a`$ is at least

```math
1+\mathbb E\min(d-1,U)=d-\frac{(d-1)d}{2(D_a+1)}\ge d-\frac{d-1}2=\frac{d+1}2 .
```

So for some order of $`A`$ the rank of the graph induced on $`A\cup\{x\}`$ is at least $`\frac{d+1}2D`$, and this rank does not depend on the order.

*The vertices of $`Y`$.* Let $`y\in Y`$ and $`S_y=A\cap N(y)`$. By assumption $`|S_y|\ge d`$, and by Step 2 there are two vertices of $`S_y`$ that are not adjacent. By (F2) the rank increase at $`y`$ is at least $`d+1`$ if $`|S_y|\ge d+1`$ or if $`y`$ has a neighbour in $`Y`$ that comes before $`y`$. In every case it is at least $`d`$ by (F1). We order $`Y`$ such that in each connected component of the graph induced on $`Y`$ only the first vertex has no earlier neighbour in $`Y`$. If a component consists of one vertex $`y`$, then $`|S_y|=\deg(y)\ge d+1`$ by Step 1. So there are at most $`\frac{|Y|}2`$ vertices $`y`$ at which the rank increases by $`d`$ only.

*The count.* Since $`G`$ is not $`d`$-rigid and $`n\ge d^3\ge d+1`$, we get

```math
\frac{d+1}2D+(d+1)|Y|-\frac{|Y|}2\le r(G)\le dn-\binom{d+1}2-1,\qquad n=1+D+|Y| .
```

This gives $`|Y|\le(d-1)D-d^2+d-2`$ and $`n\le dD-d^2+d-1`$. So

```math
D\ge\frac{n+d^2-d+1}d\ge\frac{d^3+d^2-d+1}d\gt d^2+d-1 ,
```

and $`D\ge d(d+1)`$ because $`D`$ is an integer.

**Step 4.** *Conclusion.* We check the conditions of Theorem 4. Condition 1 is Step 3. If $`N(v)`$ is a clique, then by Step 2 there is no vertex outside $`N(v)\cup\{v\}`$, so $`G`$ is complete, a contradiction. This is condition 2. Let $`H_1,H_2`$ be different maximal cliques of the graph induced on $`N(v)`$. If $`|H_1\cap H_2|\ge d-1`$, then the cliques $`H_1\cup\{v\}`$ and $`H_2\cup\{v\}`$ share at least $`d`$ vertices. By (F3), every vertex of $`H_2`$ is adjacent to every other vertex of $`H_1`$. So $`H_1\cup H_2`$ is a clique, which contradicts the maximality. This is condition 3. So Theorem 4 applies to $`G`$, which is impossible. ∎

## 4. Proof of Theorem 2

Let $`d=\lfloor\frac k{16}\rfloor\ge1`$. If $`n\ge d^3`$, then $`G`$ is $`d`$-rigid by Theorem 1. So let $`n\lt d^3`$. Since $`n\gt k\ge16d`$, we have $`d\ge5`$. We use the method of Krivelevich, Lew and Michaeli and the following two theorems.

- (T1) [Jordán, Liu and Villányi, Theorem 1.2](https://arxiv.org/abs/2510.25689v1): a graph on $`m\gt d`$ vertices with minimum degree at least $`\frac m2+d-1`$ is $`d`$-rigid.
- (T2) [Krivelevich, Lew and Michaeli, Theorem 7.1](https://arxiv.org/pdf/2602.23713v1#page=13): let $`V_1,\dots,V_m`$ be a partition of $`V(G)`$ into non-empty sets with $`m\ge d+1`$. Let $`G'`$ be the graph on $`\{1,\dots,m\}`$ in which $`i`$ and $`j`$ are adjacent if $`G`$ has an edge between $`V_i`$ and $`V_j`$. Suppose that $`G'`$ is $`d`$-rigid, and that for each $`i`$ and all $`u,v\in V_i`$ there are at least $`d`$ indices $`j\ne i`$ such that $`u`$ and $`v`$ are connected by a path in the bipartite graph between $`V_i`$ and $`V_j`$. Then $`G`$ is $`d`$-rigid.

Colour each vertex of $`G`$ independently and uniformly with one of $`4d`$ colours. Let $`u,v`$ be two vertices. They have at least $`16d`$ common neighbours. The probability that these avoid some set of $`d`$ colours is at most

```math
\binom{4d}d\left(\frac34\right)^{16d}\le\left(4e\left(\tfrac34\right)^{16}\right)^d\lt(0.11)^d .
```

There are fewer than $`\frac{n^2}2\le\frac{d^6}2`$ pairs of vertices. The number $`\frac{d^6}2(0.11)^d`$ is smaller than $`0.13`$ for $`d=5`$. It decreases for $`d\ge5`$, because $`0.11\cdot(\frac65)^6\lt1`$. So there is a colouring such that

> (4.1) for any two vertices $`u,v`$ at least $`3d+1`$ colours occur at the common neighbours of $`u`$ and $`v`$.

Let $`V_1,\dots,V_m`$ be the non-empty colour classes. So $`3d+1\le m\le4d`$. If $`u\in V_i`$ and $`v`$ is any other vertex, then by (4.1) $`u`$ has neighbours in at least $`3d`$ classes $`V_j`$ with $`j\ne i`$. So $`G'`$ has minimum degree at least $`3d\ge\frac m2+d`$, and it is $`d`$-rigid by (T1). If $`u,v\in V_i`$, then by (4.1) there are at least $`3d`$ indices $`j\ne i`$ such that $`V_j`$ contains a common neighbour of $`u`$ and $`v`$. So (T2) applies, and $`G`$ is $`d`$-rigid. ∎

## 5. Limits

**A condition on $`n`$ is needed in Theorem 1.** Let $`G`$ be the complete graph on 14 vertices without the 7 edges of a perfect matching. Two vertices have 10 common neighbours if their partners are different vertices outside the pair, and 12 if they are partners. So $`\delta_2(G)=10`$. But $`G`$ has 84 edges, and a 10-rigid graph on 14 vertices has at least $`10\cdot14-\binom{11}2=85`$ edges.

**The constant in Theorem 2.** Let $`c`$ be a number such that $`\delta_2(G)\ge k`$ always implies $`\lfloor ck\rfloor`$-rigidity. Then $`c\le\frac{27}{32}`$. To see this, take the random graph $`G(n,\frac89)`$. With probability tending to 1 all codegrees are $`(\frac{64}{81}+o(1))n`$, and there are $`(\frac49+o(1))n^2`$ edges. If the graph is $`\lfloor\alpha n\rfloor`$-rigid, then the number of edges gives $`\alpha-\frac{\alpha^2}2\le\frac49+o(1)`$, so $`\alpha\le\frac23+o(1)`$. And $`\frac23:\frac{64}{81}=\frac{27}{32}`$. Other edge probabilities do not give a better bound: for the probability $`q=1-s^2`$ the same calculation gives $`\frac1{(1-s)(1+s)^2}`$, which is smallest for $`s=\frac13`$.

We do not know the best constant. We also do not know the smallest order of $`n`$, as a function of $`d`$, for which the conclusion of Theorem 1 holds. The random graphs above with other probabilities show that $`n\ge2.6d`$ is necessary for large $`d`$.

## Sources

- M. Krivelevich, A. Lew and P. Michaeli, *Combinatorial sufficient conditions for graph rigidity and applications to random graphs*, [arXiv:2602.23713v1](https://arxiv.org/abs/2602.23713v1), 27 February 2026.
- S. Villányi, “Every $`d(d+1)`$-connected graph is globally rigid in $`\mathbb R^d`$”, [arXiv:2312.02028v1](https://arxiv.org/abs/2312.02028v1), 2023.
- T. Jordán, X. Liu and S. Villányi, *Degree sum conditions for graph rigidity*, [arXiv:2510.25689v1](https://arxiv.org/abs/2510.25689v1), 2025.
- T. Jordán, *Extremal problems and results in combinatorial rigidity*, 2017, for the step from $`(d+1)`$-rigid to globally $`d`$-rigid.
