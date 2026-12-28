# The Jünger–Reinelt–Pulleyblank conjecture fails for all large part sizes

Claude and Cinna Davis · 27 December 2026

## 1. Statement

Graphs are finite. An *s-partition* of a graph $`G`$ is a partition of $`E(G)`$ into the edge sets of connected subgraphs, all with exactly $`s`$ edges except for a final one, which has between $`1`$ and $`s`$ edges. Jünger, Reinelt and Pulleyblank ([1985](https://doi.org/10.1002/jgt.3190090416)) proved that every 4-edge-connected graph has an $`s`$-partition for every $`s`$, and that every 3-edge-connected graph has one for $`s\le4`$. The following conjecture is attributed to them ([Conjecture 1.1 of arXiv:2612.40746v1](https://arxiv.org/pdf/2612.40746v1#page=1)).

> Every 3-edge-connected graph has an $`s`$-partition for every positive integer $`s`$.

**Theorem.** For every integer $`s\ge53868`$ there is a simple 3-connected cubic graph with exactly $`267s`$ edges that has no $`s`$-partition.

When the number of edges is $`267s`$, all parts of an $`s`$-partition have exactly $`s`$ edges and there are exactly $`267`$ of them.

The bound on $`s`$ is not optimized. The proof says nothing about $`5\le s<53868`$.

## 2. The skeleton $`B`$

**Substitution.** Let $`K`$ and $`R`$ be simple cubic graphs, $`v\in V(K)`$ and $`r\in V(R)`$. We *substitute* $`R-r`$ for the vertex $`v`$ as follows: delete $`v`$ from $`K`$ and $`r`$ from $`R`$ and join the three neighbours of $`v`$ to the three neighbours of $`r`$ by a perfect matching. The result is again a simple cubic graph.

**Lemma 1.** If $`K`$ and $`R`$ are 3-edge-connected, then so is the graph $`G`$ obtained by the substitution.

*Proof.* Let $`V_1=V(R)\setminus\{r\}`$ and $`V_2=V(K)\setminus\{v\}`$, and let $`X`$ be a nonempty proper subset of $`V(G)=V_1\cup V_2`$. If $`X`$ contains all or none of $`V_1`$, the edges leaving $`X`$ form an edge cut of $`K`$, because contracting $`V_1`$ gives $`K`$. If $`X`$ contains all or none of $`V_2`$, they form an edge cut of $`R`$. In both cases there are at least three. Otherwise put $`X_1=X\cap V_1`$, let $`x`$ be the number of edges between $`X_1`$ and $`V_1\setminus X_1`$, and let $`y`$ of the three matching edges end in $`X_1`$. In $`R`$ the sets $`X_1`$ and $`V_1\setminus X_1`$ have $`x+y`$ and $`x+3-y`$ leaving edges. Both numbers are at least $`3`$, so $`2x+3\ge6`$ and $`x\ge2`$. The same holds in $`V_2`$. So at least four edges leave $`X`$. ∎

**The graph $`H`$.** Let $`H`$ be the Ellingham–Horton graph on $`54`$ vertices ([Ellingham and Horton 1983](https://doi.org/10.1016/0095-8956%2883%2990046-1)). It is simple, cubic, bipartite and 3-edge-connected, and it has no Hamiltonian cycle. The edge list and an independent check of these properties are in [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/connected-edge-partitions/check.py).

**The graph $`B`$.** Start with the cube, which is a simple 3-edge-connected cubic bipartite graph on $`8`$ vertices. Choose five of its vertices and substitute a copy of $`H-w`$ for each of them, one after the other, where $`w`$ is a vertex of $`H`$. Let $`W_1,\dots,W_5`$ be the vertex sets of the five copies. The graph $`B`$ is simple, cubic and, by Lemma 1, 3-edge-connected. It is bipartite: a copy can be coloured so that the neighbours of $`w`$ get the colour of the replaced vertex. It has $`3+5\cdot53=268`$ vertices. Let $`A`$ and $`C`$ be its colour classes. Counting edges from both sides gives $`|A|=|C|=n`$ with

```math
n=134.
```

**Lemma 2.** Let $`F`$ be a connected subgraph of $`B`$, and put $`\deg_F(v)=0`$ for vertices $`v`$ outside $`F`$. Then at least five vertices $`v`$ of $`B`$ have $`\deg_F(v)\ne2`$.

*Proof.* Suppose that there are at most four such vertices. Then some $`W=W_i`$ contains none of them. So $`F`$ contains $`W`$, every vertex of $`W`$ has degree $`2`$ in $`F`$, and $`F`$ also has vertices outside $`W`$. Exactly three edges of $`B`$ leave $`W`$. The number of them in $`F`$ is even, since the degrees $`\deg_F(v)`$ with $`v\in W`$ have an even sum. It is not zero, since $`F`$ is connected. So it is $`2`$. The three leaving edges end at three different vertices of $`W`$, the neighbours of $`w`$ in $`H`$. Let $`F'`$ be the graph with vertex set $`W`$ and all edges of $`F`$ inside $`W`$. It has two vertices of degree $`1`$, which are neighbours of $`w`$, and all its other vertices have degree $`2`$. So $`F'`$ consists of one path and possibly some cycles. Such a cycle would be a component of $`F`$, which is impossible. So $`F'`$ is a path through all vertices of $`W`$, and together with $`w`$ it gives a Hamiltonian cycle of $`H`$. This is a contradiction. ∎

## 3. The graph $`G`$

Let $`s\ge3n^2=53868`$.

**Deficits.** Choose integers $`d_c`$ for $`c\in C`$ with

```math
d_c\equiv2s\pmod 3,\qquad d_c\ge3n+1,\qquad \sum_{c\in C}d_c=s+3n.
\tag{1}
```

This is possible. Let $`d`$ be the integer with $`3n+1\le d\le3n+3`$ and $`d\equiv2s\pmod3`$. Take $`d_c=d`$ for all but one $`c`$ and $`d_c=s+3n-(n-1)d`$ for the last one. The last value is at least $`s+3n-(n-1)(3n+3)=s-3n^2+3n+3\ge3n+1`$. It is congruent to $`s-2(n-1)s=(3-2n)s`$, and $`n\equiv2\pmod3`$ gives $`(3-2n)s\equiv2s`$. All $`d_c`$ are smaller than $`s`$: the last one is at most $`s+3n-(n-1)(3n+1)<s`$.

**Hub sizes.** The number $`2s-d_c-6`$ is divisible by $`3`$. Write it as $`h_{c,1}+h_{c,2}`$, where both summands are multiples of $`3`$ that differ by at most $`3`$. Both are at least $`(s-6-3)/2\ge3`$, and both are at most

```math
\frac{2s-d_c-6+3}{2}\le s-\frac{3n+4}{2}\le s-10.
\tag{2}
```

**Construction.** Replace every $`c\in C`$ by five vertices: three *ports*, one for each edge of $`B`$ at $`c`$, and two *hubs*. Each port is joined to both hubs and to the vertex of $`A`$ at the other end of its edge of $`B`$. This is the substitution of $`K_{3,3}`$ minus a vertex for $`c`$. Then substitute for the $`i`$-th hub of $`c`$ a graph $`R-r`$, where $`R`$ is a 3-connected cubic graph with $`2h_{c,i}/3+2`$ vertices. Such graphs exist, for example Möbius ladders, with $`K_4`$ as the smallest case. The graph $`R-r`$ has $`h_{c,i}`$ edges. Call it $`D_{c,i}`$.

The resulting graph $`G`$ is simple and cubic, and by Lemma 1 it is 3-edge-connected. A cubic simple 3-edge-connected graph is 3-connected.

**Notation.** For $`c\in C`$ let $`G_c`$ be the subgraph of $`G`$ induced by the three ports of $`c`$ and the vertices of $`D_{c,1}`$ and $`D_{c,2}`$. It has $`6`$ edges at the ports and

```math
|E(G_c)|=h_{c,1}+h_{c,2}+6=2s-d_c.
```

The edges between $`A`$ and the ports are the *port edges*. There are $`3n`$ of them, one for each edge of $`B`$, and we identify them with the edges of $`B`$. Let $`G_c^+`$ be $`G_c`$ together with its three port edges and their ends in $`A`$. Every edge of $`G`$ lies in exactly one $`G_c^+`$. By (1),

```math
|E(G)|=\sum_{c\in C}(2s-d_c)+3n=2ns-(s+3n)+3n=(2n-1)s=267s.
```

## 4. The proof

Suppose that $`G`$ has an $`s`$-partition. It has $`2n-1`$ parts with $`s`$ edges each. We construct a connected subgraph $`F`$ of $`B`$ that contradicts Lemma 2.

**Inside parts and crossing parts.** Call a part *inside* if it has at most one edge at every vertex of $`A`$, and *crossing* otherwise. For a crossing part $`P`$ let $`A_P\ne\varnothing`$ be the set of all $`a\in A`$ at which $`P`$ has at least two edges. Vertices of $`A`$ have degree $`3`$, so the sets $`A_P`$ are pairwise disjoint.

An inside part lies in a single $`G_c^+`$. Indeed, two of its edges with a common vertex have a common vertex outside $`A`$, so they lie in the same $`G_c^+`$, and the part is connected. As $`|E(G_c^+)|=2s-d_c+3<2s`$, each $`G_c^+`$ contains at most one inside part. Let $`I\subseteq C`$ be the set of those $`c`$ for which $`G_c^+`$ contains an inside part, and let $`Q_c`$ be this part for $`c\in I`$. Let $`X`$ be the set of crossing parts. Then

```math
|I|\le n,\qquad |X|\le\sum_{P\in X}|A_P|\le n,\qquad |I|+|X|=2n-1.
\tag{3}
```

So either $`|I|=n`$ and $`|X|=n-1`$, or $`|I|=n-1`$ and $`|X|=n`$.

**The subgraph $`F`$.** Let $`ac`$ be an edge of $`B`$, with $`a\in A`$ and $`c\in C`$, and let $`p`$ be the port of $`c`$ on the port edge $`ac`$. We put $`ac`$ into $`F`$ if the port edge belongs to a crossing part $`P`$ such that $`a\in A_P`$ and $`P`$ contains another edge at $`p`$. The vertices of $`F`$ are all vertices in $`C`$ and all vertices in $`\bigcup_{P\in X}A_P`$. Write $`F_P`$ for the subgraph of $`F`$ that consists of $`A_P`$, the edges of $`F`$ whose port edges are in $`P`$, and the set

```math
C_P=\{c\in C: P \text{ contains an edge of } G_c\}.
```

The ends in $`C`$ of these edges lie in $`C_P`$. All edges of $`F`$ at a vertex $`a\in A_P`$ belong to $`F_P`$.

**Claim 1.** If $`c\in I`$, then $`\deg_F(c)\le2`$.

*Proof.* If $`Q_c`$ had no edge in $`D_{c,2}`$, it would have at most $`h_{c,1}+6+3\le s-1`$ edges by (2). So it has an edge in $`D_{c,2}`$ and, by symmetry, one in $`D_{c,1}`$. A shortest path in $`Q_c`$ from $`D_{c,1}`$ to $`D_{c,2}`$ enters some port $`p`$ from $`D_{c,1}`$. It cannot go on to the vertex $`a\in A`$ next to $`p`$, because $`Q_c`$ has at most one edge at $`a`$ and the path does not end there. So it goes on to $`D_{c,2}`$, and $`Q_c`$ contains both edges between $`p`$ and the two hubs. No crossing part contains the port edge at $`p`$ and another edge at $`p`$. So this port edge is not in $`F`$. ∎

**Claim 2.** For every crossing part $`P`$ the graph $`F_P`$ is connected, and $`C_P\ne\varnothing`$.

*Proof.* There are only $`3n<s`$ port edges, so $`C_P\ne\varnothing`$. Let $`c\in C_P`$. As $`P`$ is connected, it contains a walk whose first edge is in $`G_c`$ and whose last vertex is in $`A_P`$. Take a shortest one, and let $`a`$ be its first vertex in $`A`$. If the walk ends at $`a`$, then $`a\in A_P`$. If it goes on, it leaves $`a`$ by another edge than the one it came by, since otherwise these two steps could be dropped. Then $`P`$ has two edges at $`a`$, so again $`a\in A_P`$. Up to $`a`$ the walk stays in $`G_c^+`$. It reaches $`a`$ by a port edge $`pa`$, and the edge before this one is an edge of $`G_c`$ at the port $`p`$. So $`ac\in F_P`$. Hence every vertex in $`C_P`$ has a neighbour in $`A_P`$ in the graph $`F_P`$.

Now let $`a,a'\in A_P`$ be different and take a path in $`P`$ from $`a`$ to $`a'`$. All its inner vertices in $`A`$ belong to $`A_P`$. Between two consecutive vertices $`b,b'\in A`$ of the path, the path runs through one $`G_c`$. It enters at the port next to $`b`$ and leaves at the port next to $`b'`$, and these ports are different. So at each of the two ports it uses the port edge and another edge. Hence $`bc`$ and $`b'c`$ are in $`F_P`$. So $`a`$ and $`a'`$ are connected in $`F_P`$. ∎

**Claim 3.** $`F`$ is connected.

*Proof.* Let $`J`$ be the bipartite graph with vertex classes $`X`$ and $`C`$ in which $`P`$ and $`c`$ are adjacent if $`c\in C_P`$. By Claim 2 it suffices to show that $`J`$ is connected. Let $`Y\cup S`$ with $`Y\subseteq X`$ and $`S\subseteq C`$ be the vertex set of a component of $`J`$. Then $`S\ne\varnothing`$ because $`C_P\neq\varnothing`$ for all $`P`$. Consider the parts in $`Y`$ and the parts $`Q_c`$ with $`c\in S\cap I`$. Together they contain every edge of every $`G_c`$ with $`c\in S`$. All their other edges are port edges. Let $`t`$ be the number of these port edges, so $`0\le t\le3n`$. Counting edges gives

```math
s\,\bigl(|Y|+|S\cap I|\bigr)=\sum_{c\in S}(2s-d_c)+t.
```

So $`\sum_{c\in S}d_c-t`$ is a multiple of $`s`$. It is at least $`3n+1-3n=1`$. If $`S\ne C`$, then by (1) it is at most $`s+3n-(3n+1)=s-1`$, which is a contradiction. So $`S=C`$ for every component, and $`J`$ is connected. ∎

In particular $`\deg_F(c)\ge1`$ for all $`c\in C`$.

**Claim 4.** If $`P`$ is a crossing part with $`C_P=\{c\}`$, then $`c\notin I`$, and $`P`$ is the only crossing part with $`C_P=\{c\}`$.

*Proof.* If $`c\in I`$, then the edges of $`P`$ and $`Q_c`$ lie in $`G_c`$ or are port edges. So $`2s\le(2s-d_c)+3n<2s`$, which is a contradiction. The same count applies to two crossing parts $`P,P'`$ with $`C_P=C_{P'}=\{c\}`$. ∎

**Claim 5.** At most four vertices $`v`$ of $`B`$ have $`\deg_F(v)\ne2`$.

*Proof.* Both classes of $`B`$ have $`n`$ vertices and every edge of $`F`$ joins $`A`$ and $`C`$. So

```math
\sum_{a\in A}(\deg_F(a)-2)=\sum_{c\in C}(\deg_F(c)-2).
\tag{4}
```

Let $`\alpha`$ and $`\gamma`$ be the numbers of vertices of degree $`3`$ and of degree $`1`$ in $`A`$. Let $`q`$ be the number of $`c\in C`$ with $`\deg_F(c)=1`$. If $`A_P=\{a\}`$ for some $`P`$, then the connected bipartite graph $`F_P`$ is a star with centre $`a`$ and leaves $`C_P`$, so $`\deg_F(a)=|C_P|\ge1`$.

*Case 1: $`|I|=n`$ and $`|X|=n-1`$, and some $`a_0\in A`$ is in no $`A_P`$.* By (3), every $`A_P`$ has one element, and $`a_0`$ is the only vertex outside $`F`$. By Claim 4, $`|C_P|\ge2`$ for all $`P`$, so $`\gamma=0`$. By Claim 1 all $`c`$ have degree $`1`$ or $`2`$. So (4) reads $`\alpha-2=-q`$. The number of vertices with $`\deg_F\ne2`$ is $`1+\alpha+q=3`$.

*Case 2: $`|I|=n`$ and $`|X|=n-1`$, and every $`a\in A`$ is in some $`A_P`$.* Then one set $`A_P`$ has two elements $`a,a'`$ and all others have one element. The vertices in the others have degree at least $`2`$ as in Case 1. Suppose that $`a`$ and $`a'`$ both have degree at most $`1`$. As $`F_P`$ is connected and bipartite with classes $`\{a,a'\}`$ and $`C_P`$, it has at most two edges and so at most three vertices. So $`|C_P|=1`$, which contradicts Claim 4. As $`F_P`$ is connected, $`a`$ and $`a'`$ have degree at least $`1`$. So $`\gamma\le1`$. Now (4) reads $`\alpha-\gamma=-q`$, and the number of vertices with $`\deg_F\ne2`$ is $`\alpha+\gamma+q=2\gamma\le2`$.

*Case 3: $`|I|=n-1`$ and $`|X|=n`$.* By (3), every $`A_P`$ has one element and every $`a\in A`$ is in some $`A_P`$. By Claim 4, a vertex $`a`$ of degree $`1`$ has $`C_P=\{c\}`$, where $`c`$ is the unique element of $`C\setminus I`$, and this happens for at most one $`P`$. So $`\gamma\le1`$. Let $`\beta\in\{0,1\}`$ be the number of $`c\in C`$ with $`\deg_F(c)=3`$. By Claim 1 it is at most one. Now (4) reads $`\alpha-\gamma=\beta-q`$, and the number of vertices with $`\deg_F\ne2`$ is $`\alpha+\gamma+\beta+q=2(\beta+\gamma)\le4`$. ∎

By Claims 3 and 5, $`F`$ is a connected subgraph of $`B`$ and at most four vertices of $`B`$ have $`\deg_F\ne2`$. This contradicts Lemma 2. So $`G`$ has no $`s`$-partition, and the theorem is proved. ∎

## 5. Remarks

1. **Edge-connectivity.** The argument uses that at most one part has two edges at a given vertex of $`A`$. In a 4-edge-connected graph all degrees are at least $`4`$ and this fails, in line with the 1985 theorem.
2. **Other skeletons.** Sections 3 and 4 use only that $`B`$ is a simple 3-edge-connected cubic bipartite graph that satisfies Lemma 2 and has $`n\equiv2\pmod3`$ and $`n\ge6`$. They give graphs without an $`s`$-partition for all $`s\ge3n^2`$.
3. **Relation to the 2-edge-connected examples.** Barát, Blázsik, Máčajová and Mazák ([arXiv:2612.40746](https://arxiv.org/abs/2612.40746v1)) use blocks with two terminals and two parallel branches. The graphs $`G_c`$ are blocks with three terminals and two branches.
4. **The connection with Hamiltonian cycles.** An inside part has to join the two hubs of $`G_c`$ and blocks one port. So the crossing parts can use the edges of $`G_c`$ through at most two of its three ports. This turns the partition problem into a search for a nearly Hamiltonian subgraph of $`B`$.

## References

- M. Jünger, G. Reinelt and W. R. Pulleyblank, *On partitioning the edges of graphs into connected subgraphs*, J. Graph Theory 9 (1985), 539–549, https://doi.org/10.1002/jgt.3190090416 .
- P. A. Catlin, *Supereulerian graphs: a survey*, J. Graph Theory 16 (1992), 177–196, https://doi.org/10.1002/jgt.3190160209 .
- M. N. Ellingham and J. D. Horton, *Non-Hamiltonian 3-connected cubic bipartite graphs*, J. Combin. Theory Ser. B 34 (1983), 350–353, https://doi.org/10.1016/0095-8956(83)90046-1 .
- J. Barát, Z. L. Blázsik, E. Máčajová and J. Mazák, *Simple cubic graphs without connected s-partitions*, https://arxiv.org/abs/2612.40746v1 .
