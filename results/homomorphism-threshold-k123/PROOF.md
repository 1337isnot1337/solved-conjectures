# The homomorphism threshold of $`K_{1,2,3}`$ is larger than $`1/3`$

Graphs are finite and simple. A graph is $`H`$-free if it has no subgraph isomorphic to $`H`$. The homomorphism threshold $`\delta_{\hom}(H)`$ is the infimum of all $`\alpha\ge0`$ for which there is an $`H`$-free graph $`F`$ such that every $`H`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$ has a homomorphism to $`F`$.

[Conjecture 1.2 of Gishboliner, Huang and Liu](https://arxiv.org/pdf/2608.24623#page=3) says that $`\delta_{\hom}(K_{1,s,t})=\max\bigl(\frac13,\frac s{1+s+t}\bigr)`$ for all integers $`1\le s\le t`$. For $`s=2`$, $`t=3`$ the conjectured value is $`\frac13`$.

**Theorem 1.** $`\delta_{\hom}(K_{1,2,3})\ge\dfrac{15}{44}>\dfrac13`$.

So the conjecture is false. The proof has two parts. Section 1 turns a graph $`Q`$ that is not 3-colourable and has a certain covering property into a lower bound for the threshold. Section 2 gives such a graph with 21 vertices.

## 1. The reduction

**Proposition 2.** Let $`2\le s\le t`$. Let $`Q`$ be a $`K_{1,s,t}`$-free graph that is not $`t`$-colourable. Let $`W_1,\dots,W_M\subseteq V(Q)`$ be sets, repetitions allowed, such that every induced graph $`Q[W_j]`$ has maximum degree at most $`s-1`$ and every vertex of $`Q`$ lies in at least $`L`$ of the sets, where $`L\geq1`$. Then

```math
\delta_{\hom}(K_{1,s,t})\ \ge\ \frac{L}{L+M}.
```

With $`Q=K_{t+1}`$ and all $`s`$-subsets of $`V(Q)`$ this is the lower bound $`\frac s{1+s+t}`$ of [Theorem 1.1 in the paper](https://arxiv.org/pdf/2608.24623#page=2), and the construction below is a variant of the one given there.

*Proof.* Let $`V(Q)=\{1,\dots,m\}`$ and let $`C\ge1`$ be an integer. Put $`k=sm\,C^m`$. For every $`N\ge1`$ we define a graph $`G`$ with the following vertices.

- $`v_i^c`$ for $`1\le i\le m`$ and $`1\le c\le k`$. For each $`c`$ the vertices $`v_1^c,\dots,v_m^c`$ span a copy $`Q^c`$ of $`Q`$, with $`v_i^c`$ in the role of $`i`$. There are no edges between different copies. Let $`V`$ be the set of all $`v_i^c`$.
- For every matrix $`\pi=(\pi_{hi})`$ with $`s`$ rows and $`m`$ columns whose entries are $`sm`$ different elements of $`\{1,\dots,k\}`$, a clique $`Y_\pi=\{y_\pi^1,\dots,y_\pi^s\}`$. The vertex $`y_\pi^h`$ is joined to the $`m`$ vertices $`v_i^{c}`$ with $`c=\pi_{hi}`$, one for each $`i`$. Let $`Y`$ be the union of all $`Y_\pi`$. There are no edges between different $`Y_\pi`$.
- Independent sets $`A`$ and $`B=B_1\cup\dots\cup B_M`$ with $`|A|=LN`$ and $`|B_j|=N`$. All edges between $`A`$ and $`B\cup Y`$ are present. A vertex of $`B_j`$ is joined to $`v_i^c`$ for all $`i\in W_j`$ and all $`c`$.

There are no edges between $`A`$ and $`V`$ or between $`B`$ and $`Y`$.

*Minimum degree.* We have $`|G|=(L+M)N+|V|+|Y|`$, where $`|V|+|Y|`$ does not depend on $`N`$. Vertices in $`A`$ have degree at least $`MN\ge LN`$. Vertices in $`B\cup Y`$ are joined to all of $`A`$. A vertex $`v_i^c`$ is joined to all $`B_j`$ with $`i\in W_j`$. So $`\delta(G)\ge LN`$.

*$`G`$ is $`K_{1,s,t}`$-free.* Otherwise for some vertex $`w`$ the graph $`G[N(w)]`$ contains a copy $`K`$ of $`K_{s,t}`$. The graph $`K`$ is connected, it has $`s+t`$ vertices and its minimum degree is $`s`$.

- Let $`w\in A`$. In $`N(w)=B\cup Y`$ the only edges are those of the cliques $`Y_\pi`$. So all components have at most $`s`$ vertices, a contradiction.
- Let $`w\in B_j`$. Then $`N(w)`$ consists of $`A`$ and all $`v_i^c`$ with $`i\in W_j`$. There are no edges between $`A`$ and $`V`$, so $`G[N(w)]`$ has maximum degree at most $`s-1`$, a contradiction.
- Let $`w=y_\pi^h`$. Then $`N(w)`$ consists of $`A`$, of $`Y_\pi\setminus\{w\}`$ and of the $`m`$ neighbours of $`w`$ in $`V`$. These $`m`$ vertices lie in different copies of $`Q`$, and they are not adjacent to $`A`$ or to other vertices of $`Y_\pi`$, because the entries of $`\pi`$ are different. So they are isolated in $`G[N(w)]`$. Hence $`K\subseteq G[A\cup Y_\pi\setminus\{w\}]`$. The set $`A`$ is independent and $`K`$ is complete bipartite, so all vertices of $`K`$ in $`A`$ belong to the same class of $`K`$. The other class has at least $`s`$ vertices, all from $`Y_\pi\setminus\{w\}`$. This set has only $`s-1`$ elements, a contradiction.
- Let $`w=v_i^c`$. Then $`N(w)`$ consists of all $`B_j`$ with $`i\in W_j`$, of the vertices $`v_h^c`$ with $`h\in N_Q(i)`$, and of some vertices of $`Y`$. A vertex $`y\in Y\cap N(w)`$ is isolated in $`G[N(w)]`$: its only neighbour in $`Q^c`$ is $`w`$, the other vertices in its clique are not adjacent to $`w`$, and it has no neighbours in $`B`$. A vertex of $`B_j`$ with $`i\in W_j`$ has in $`N(w)`$ only the neighbours $`v_h^c`$ with $`h\in W_j\cap N_Q(i)`$. These are at most $`s-1`$. So $`K`$ has no vertex in $`Y`$ or $`B`$. Then $`K\subseteq Q^c[N(w)\cap V(Q^c)]`$, and $`Q`$ contains $`K_{1,s,t}`$, a contradiction.

*Small homomorphic images.* Let $`f:G\to F`$ be a homomorphism to a graph $`F`$ with at most $`C`$ vertices. We show that $`F`$ contains $`K_{1,s,t}`$. For each $`c`$ we get a map $`i\mapsto f(v_i^c)`$ from $`V(Q)`$ to $`V(F)`$. There are at most $`C^m`$ such maps, so $`sm`$ different values of $`c`$ give the same map $`g`$. Let $`\pi`$ be a matrix with these $`sm`$ values as entries, and put $`z_h=f(y_\pi^h)`$. The vertices $`z_1,\dots,z_s`$ are pairwise adjacent, and each of them is adjacent to all vertices $`g(i)`$. Let $`U=g(V(Q))`$. Since $`g`$ is a homomorphism from $`Q`$ to $`F[U]`$, the graph $`F[U]`$ is not $`t`$-colourable. So it has a vertex $`u`$ with $`t`$ neighbours $`u_1,\dots,u_t`$ in $`U`$, because a graph with maximum degree less than $`t`$ is $`t`$-colourable. The vertices $`z_1,\dots,z_s,u,u_1,\dots,u_t`$ are different, and the classes $`\{z_1\}`$, $`\{z_2,\dots,z_s,u\}`$ and $`\{u_1,\dots,u_t\}`$ give a copy of $`K_{1,s,t}`$ in $`F`$.

*Conclusion.* Let $`\alpha<\frac L{L+M}`$ and let $`F`$ be a $`K_{1,s,t}`$-free graph. Apply the construction with $`C=|F|`$. If $`N`$ is large, then $`\delta(G)\ge\alpha|G|`$, and $`G`$ has no homomorphism to $`F`$. So $`\delta_{\hom}(K_{1,s,t})\ge\alpha`$. $`\square`$

## 2. The graph

Let $`Q`$ be the graph with the 21 vertices

```math
x,\ y,\ d,\ e_1,\ e_2,\quad z_{ij},\ p_{ij},\ q_{ij},\ r_{ij}\quad(i,j\in\{1,2\})
```

and the following 35 edges.

- $`xy`$ and $`xd`$, and the triangle $`d\,e_1e_2`$.
- For all $`i,j`$ the triangle $`z_{ij}\,p_{ij}\,q_{ij}`$ and the edges $`p_{ij}x`$, $`q_{ij}e_i`$ and $`r_{ij}z_{ij}`$.
- For each $`i`$ the triangle $`y\,r_{i1}r_{i2}`$.

**Lemma 3.** $`Q`$ is not 3-colourable.

*Proof.* Consider a colouring of $`Q`$ with three colours, and let $`\alpha`$ be the colour of $`x`$. We use the following fact. In a properly coloured triangle all three colours occur, so if two of its vertices do not have the colour $`\alpha`$, then the third one has it. The vertex $`d`$ does not have the colour $`\alpha`$. So one of $`e_1,e_2`$ has it, say $`e_i`$. For $`j=1,2`$ the vertex $`p_{ij}`$ is adjacent to $`x`$, and $`q_{ij}`$ is adjacent to $`e_i`$. So $`z_{ij}`$ has the colour $`\alpha`$, and its neighbour $`r_{ij}`$ does not. Then the triangle $`y\,r_{i1}r_{i2}`$ shows that $`y`$ has the colour $`\alpha`$. But $`y`$ is adjacent to $`x`$. $`\square`$

**Lemma 4.** $`Q`$ is $`K_{1,2,3}`$-free.

*Proof.* The central vertex of a copy has degree at least 5. Only $`x`$ and $`y`$ have degree at least 5. The neighbourhood $`\{y,d,p_{11},p_{12},p_{21},p_{22}\}`$ of $`x`$ is independent. The neighbourhood $`\{x,r_{11},r_{12},r_{21},r_{22}\}`$ of $`y`$ spans only the edges $`r_{11}r_{12}`$ and $`r_{21}r_{22}`$. Neither contains $`K_{2,3}`$. $`\square`$

**Lemma 5.** There are 232 sets $`W\subseteq V(Q)`$, counted with multiplicity, such that every $`Q[W]`$ has maximum degree at most 1 and every vertex lies in exactly 120 of the sets.

*Proof.* The following permutations are automorphisms of $`Q`$: the exchange of the indices $`i=1`$ and $`i=2`$ everywhere, and for each fixed $`i`$ the exchange of $`j=1`$ and $`j=2`$. They generate a group $`\Gamma`$ of order 8. Its orbits on $`V(Q)`$ are $`\{x\}`$, $`\{y\}`$, $`\{d\}`$, $`\{e_1,e_2\}`$ and the four sets of all $`z_{ij}`$, of all $`p_{ij}`$, of all $`q_{ij}`$ and of all $`r_{ij}`$.

Take the seven sets $`S`$ in the table, with the given weights. The weights have the sum 29.

| No. | Weight | Set $`S`$ | Edges inside $`S`$ |
| --- | --- | --- | --- |
| 1 | 2 | $`y,d,e_2,\ z_{21},z_{22},\ p_{11},p_{12},p_{21},p_{22},\ q_{11},q_{12},\ r_{11}`$ | $`yr_{11},\ de_2,\ p_{11}q_{11},\ p_{12}q_{12},\ p_{21}z_{21},\ p_{22}z_{22}`$ |
| 2 | 6 | $`y,d,e_2,\ z_{12},z_{21},z_{22},\ p_{11},p_{21},p_{22},\ q_{11},q_{12},\ r_{11}`$ | $`yr_{11},\ de_2,\ p_{11}q_{11},\ q_{12}z_{12},\ p_{21}z_{21},\ p_{22}z_{22}`$ |
| 3 | 6 | $`y,d,e_2,\ z_{12},z_{21},z_{22},\ p_{11},p_{12},p_{21},p_{22},\ q_{11},\ r_{11}`$ | $`yr_{11},\ de_2,\ p_{11}q_{11},\ p_{12}z_{12},\ p_{21}z_{21},\ p_{22}z_{22}`$ |
| 4 | 10 | $`x,e_2,\ p_{22},\ q_{11},q_{12},q_{21},\ r_{11},r_{12},r_{21},r_{22}`$ | $`xp_{22},\ e_2q_{21},\ r_{11}r_{12},\ r_{21}r_{22}`$ |
| 5 | 3 | $`x,e_1,e_2,\ z_{11},z_{12},z_{21},z_{22},\ r_{11},r_{21}`$ | $`e_1e_2,\ r_{11}z_{11},\ r_{21}z_{21}`$ |
| 6 | 1 | $`x,d,\ z_{11},z_{12},z_{21},z_{22},\ q_{11},q_{12},q_{21},q_{22}`$ | $`xd,\ q_{ij}z_{ij}\ (i,j\in\{1,2\})`$ |
| 7 | 1 | $`x,y,\ z_{11},z_{12},z_{21},z_{22},\ q_{11},q_{12},q_{21},q_{22}`$ | $`xy,\ q_{ij}z_{ij}\ (i,j\in\{1,2\})`$ |

In each row the edges are pairwise disjoint, so $`Q[S]`$ has maximum degree at most 1. For each row take the eight images of $`S`$ under $`\Gamma`$, each as often as the weight says. These are $`8\cdot29=232`$ sets. A vertex $`v`$ lies in $`8\,|S\cap O|/|O|`$ of the eight images of $`S`$, where $`O`$ is the orbit of $`v`$. So we need for each orbit the sum of the weights times $`|S\cap O|/|O|`$. The next table gives the summands for the rows 1 to 7.

| Orbit | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Sum |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $`x`$ | 0 | 0 | 0 | 10 | 3 | 1 | 1 | 15 |
| $`y`$ | 2 | 6 | 6 | 0 | 0 | 0 | 1 | 15 |
| $`d`$ | 2 | 6 | 6 | 0 | 0 | 1 | 0 | 15 |
| $`e_i`$ | 1 | 3 | 3 | 5 | 3 | 0 | 0 | 15 |
| $`z_{ij}`$ | 1 | 4.5 | 4.5 | 0 | 3 | 1 | 1 | 15 |
| $`p_{ij}`$ | 2 | 4.5 | 6 | 2.5 | 0 | 0 | 0 | 15 |
| $`q_{ij}`$ | 1 | 3 | 1.5 | 7.5 | 0 | 1 | 1 | 15 |
| $`r_{ij}`$ | 0.5 | 1.5 | 1.5 | 10 | 1.5 | 0 | 0 | 15 |

Every vertex lies in $`8\cdot15=120`$ of the sets. $`\square`$

*Proof of Theorem 1.* By Lemmas 3, 4 and 5 we can use Proposition 2 with $`s=2`$, $`t=3`$, $`M=232`$ and $`L=120`$. This gives $`\frac{120}{352}=\frac{15}{44}`$. $`\square`$

## 3. Bounded VC-dimension

The VC-dimension of a graph is the VC-dimension of the family of its neighbourhoods. In the VC-bounded threshold $`\delta^{VC}_{\hom}(H)`$ the graph $`F`$ may depend on a number $`D`$, and only graphs $`G`$ of VC-dimension at most $`D`$ are considered. The number $`\alpha`$ has to work for every $`D`$. So $`\delta^{VC}_{\hom}(H)\le\delta_{\hom}(H)`$. This is not the VC-dimension threshold $`\delta_{VC}(H)`$ of Gishboliner, Huang and Liu, which is about the VC-dimension of maximal $`H`$-free graphs.

**Proposition 6.** The bound in Proposition 2 also holds for $`\delta^{VC}_{\hom}(K_{1,s,t})`$. In particular $`\delta^{VC}_{\hom}(K_{1,2,3})\ge\frac{15}{44}`$.

*Proof.* We show that the VC-dimension of $`G`$ is bounded by a number that depends only on $`s`$, $`m`$ and $`M`$, and not on $`C`$ or $`N`$. Let $`T`$ be a set of vertices that is shattered by neighbourhoods.

- Two vertices of $`A`$ have the same neighbours, so no neighbourhood contains exactly one of them. Hence $`|T\cap A|\le1`$. In the same way $`|T\cap B_j|\le1`$ for each $`j`$, so $`|T\cap B|\le M`$.
- Let $`a=|T\cap Y|`$. Neighbourhoods of vertices of $`A`$ contain all of $`T\cap Y`$, and those of vertices of $`B`$ contain nothing of it. Each vertex of $`Y`$ has $`m`$ neighbours in $`V`$ and $`s-1`$ in $`Y`$. So at most $`a(m+s-1)`$ vertices of $`V\cup Y`$ have a neighbour in $`T\cap Y`$. All $`2^a`$ subsets occur, so $`2^a\le a(m+s-1)+2`$. This bounds $`a`$.
- Let $`a'=|T\cap V|`$. The neighbourhood of a vertex of $`A`$ contains nothing of $`V`$, and that of a vertex of $`V\cup Y`$ contains at most $`m`$ vertices of $`V`$. Neighbourhoods of vertices of $`B`$ have at most $`M`$ different intersections with $`V`$. So at most $`M`$ subsets of $`T\cap V`$ have more than $`m`$ elements. If $`a'>m`$, there are at least $`a'-m`$ such subsets. Hence $`a'\le m+M`$. $`\square`$

## 4. What remains open

- The exact value of $`\delta_{\hom}(K_{1,2,3})`$. We did not try to find the best graph $`Q`$. The threshold is at least $`\frac{15}{44}`$, and at most $`\frac12`$ by the Erdős–Stone theorem.
- The conjecture for other pairs $`(s,t)`$. The theorem of Gishboliner, Huang and Liu that it holds if $`(t-s+1)^2\le s`$ and $`3s\ge2+2t`$ is not affected.

[check.py](check.py) tests the graph, the table and a small case of the graph $`G`$. The proof does not depend on it.
