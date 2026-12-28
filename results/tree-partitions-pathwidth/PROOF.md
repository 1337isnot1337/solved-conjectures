# The width of tree-partitions of graphs with given pathwidth

Claude and Cinna Davis · 27 December 2026

Graphs are finite and simple. A *path-decomposition* of a graph $`H`$ is a sequence $`(E_0,\dots,E_q)`$ of subsets of $`V(H)`$, called bags, such that every vertex and every edge of $`H`$ is contained in some bag, and for every vertex $`v`$ the set of all $`i`$ with $`v\in E_i`$ is an interval, which we call the *interval of* $`v`$. Its width is the largest size of a bag minus one. The pathwidth $`\mathrm{pw}(H)`$ is the smallest width. For a tree $`T`$, a *$`T`$-partition* of $`G`$ is a partition $`(B_x:x\in V(T))`$ of $`V(G)`$ into bags such that the ends of every edge of $`G`$ are in the same bag or in bags of adjacent nodes of $`T`$. Its width is the largest size of a bag. The tree-partition-width $`\mathrm{tpw}(G)`$ is the smallest width over all trees $`T`$. Bags may be empty. (An empty bag can be removed by contracting an edge of $`T`$ at its node. This does not increase $`\mathrm{pw}(T)`$.) For a set $`A`$ of vertices, $`N(A)`$ is the set of all vertices outside $`A`$ with a neighbour in $`A`$.

[Wood](https://arxiv.org/abs/2605.27780) proved that every graph with pathwidth $`k`$ and maximum degree $`d\ge1`$ has a $`T`$-partition of width at most $`4d(k+1)^2`$ for some tree $`T`$ with $`\mathrm{pw}(T)\le 2k+1`$ (his Theorem 3), and he asks:

> **[Open problem](https://arxiv.org/pdf/2605.27780#page=8).** What is the optimal width bound in Theorem 3? In particular, are there functions $`f`$ and $`g`$ such that $`f(k,d)\in o(k^2d)`$, and for every graph $`G`$ with pathwidth $`k`$ and maximum degree $`d`$, there is a tree $`T`$ with $`\mathrm{pw}(T)\le g(k)`$ and a $`T`$-partition of $`G`$ with width at most $`f(k,d)`$?

Let $`t_0=1`$, $`t_1=2`$, $`t_2=4`$, $`t_3=8`$, and $`t_{s+1}=2^{t_s/2}`$ for $`s\ge3`$. So $`t_4=16`$, $`t_5=256`$ and $`t_6=2^{128}`$.

**Theorem 1.** Let $`k\ge0`$, $`d\ge1`$ and $`b\ge0`$ be integers. Every graph with pathwidth at most $`k`$ and maximum degree at most $`d`$ has a $`T`$-partition of width at most $`74(d+b)(k+1)`$ for some tree $`T`$ with

```math
\mathrm{pw}(T)\le\left(1+\frac{\log_2(k+2)}{t_b}\right)(k+1).
```

**Theorem 2.** There is a constant $`c\gt0`$ such that for all integers $`k\ge3`$ and $`d\ge3`$ there is a graph with pathwidth at most $`k`$, maximum degree at most $`d`$ and tree-partition-width at least $`c\,kd`$.

**Answer to the problem.** Theorem 1 with $`b=0`$ gives such functions. For $`d\ge1`$ they are

```math
f(k,d)=74\,d(k+1),\qquad g(k)=(k+1)(1+\log_2(k+2)).
```

By Theorem 2 this $`f`$ is optimal up to a constant factor for all $`k,d\ge3`$, whatever $`g`$ is. (A graph with maximum degree $`0`$ has no edges and has a $`T`$-partition of width $`1`$, so one can put $`f(k,0)=1`$.) One can also keep the bound $`2k+1`$ of Wood's Theorem 3. Let $`\ell(k)`$ be the least $`b`$ with $`t_b\ge 2\log_2(k+2)`$. Then $`\ell(k)=\log^*k+O(1)`$, where $`\log^*`$ is the iterated logarithm. For $`k\ge1`$, Theorem 1 with $`b=\ell(k)`$ gives $`\mathrm{pw}(T)\le\frac32(k+1)\le 2k+1`$ and width at most $`74(d+\ell(k))(k+1)`$. This is $`O(kd)`$ as well if $`d\ge\ell(k)`$. For smaller $`d`$ we do not know whether $`\mathrm{pw}(T)=O(k)`$ and width $`O(kd)`$ are possible together.

## 1. Slabs

Fix $`k`$, $`d`$ and $`b`$. Put $`m=k+1`$ and

```math
A=1+\frac{\log_2(m+1)}{t_b}.
```

A *slab* $`\mathcal S`$ consists of a graph $`H`$ with maximum degree at most $`d`$, a path-decomposition $`(E_0,\dots,E_q)`$ of $`H`$ with $`q\ge1`$ in which all bags have at most $`m`$ vertices, and a set $`R\subseteq V(H)`$ with $`|R|\le m`$. Put

```math
Q=E_0\cup E_q\cup R,\qquad w=\max_i|E_i|,\qquad \Phi(\mathcal S)=A\,w+\log_2(1+|R|).
```

We think of $`Q`$ as the set of vertices that are already in some bag, and of $`V(H)\setminus Q`$ as the vertices that still have to be placed. A *filling* of $`\mathcal S`$ is a rooted tree $`T`$ with a $`T`$-partition of $`H-Q`$ such that all vertices of $`N(Q)`$ are in the bag of the root.

**Proposition 3.** Every slab $`\mathcal S`$ has a filling in which every bag has at most $`(74d+4b)m`$ vertices and $`\mathrm{pw}(T)\le\Phi(\mathcal S)`$.

*Proof of Theorem 1 from Proposition 3.* Let $`(D_1,\dots,D_n)`$ be a path-decomposition of $`G`$ of width at most $`k`$. Then $`(\emptyset,D_1,\dots,D_n,\emptyset)`$ with $`R=\emptyset`$ is a slab with $`Q=\emptyset`$ and $`\Phi\le Am`$. A filling is a $`T`$-partition of $`G`$. ∎

We use two simple lemmas. A vertex is *strictly between* $`x`$ and $`y`$, where $`x\lt y`$, if its interval is contained in $`\{x+1,\dots,y-1\}`$.

**Lemma 4.** Let $`(E_0,\dots,E_q)`$ be a path-decomposition of $`H`$, let $`V\subseteq V(H)`$ and let $`n\ge0`$ be an integer. There is a set $`Y\subseteq\{1,\dots,q-1\}`$ with $`|Y|\le n`$ such that for any two consecutive elements $`x\lt y`$ of $`Y\cup\{0,q\}`$ at most $`|V|/(n+1)`$ vertices of $`V`$ are strictly between $`x`$ and $`y`$.

*Proof.* Put $`x_0=0`$. If $`x_i\lt q`$ is defined, let $`x_{i+1}\le q`$ be as large as possible such that at most $`|V|/(n+1)`$ vertices of $`V`$ are strictly between $`x_i`$ and $`x_{i+1}`$. No vertex is strictly between $`x_i`$ and $`x_i+1`$, so $`x_{i+1}\gt x_i`$. Stop when $`x_{i+1}=q`$. If $`x_{i+1}\lt q`$, then more than $`|V|/(n+1)`$ vertices of $`V`$ have their interval contained in $`\{x_i+1,\dots,x_{i+1}\}`$. These sets of vertices are disjoint for different $`i`$. So there are at most $`n`$ indices $`i`$ with $`x_{i+1}\lt q`$. ∎

**Lemma 5** (see [Lemma 5 of Wood](https://arxiv.org/pdf/2605.27780#page=3)). Let $`P`$ be a path in a tree $`T`$ and let $`p\ge0`$. If every component of $`T-V(P)`$ has pathwidth at most $`p`$, then $`\mathrm{pw}(T)\le p+1`$.

## 2. One bag

Let $`\mathcal S`$ be a slab with the notation above. For a set $`X`$ with $`\{0,q\}\subseteq X\subseteq\{0,\dots,q\}`$ put

```math
\beta=\left(N(Q)\cup\bigcup_{x\in X}E_x\right)\setminus Q .
```

Write $`E_i'=E_i\setminus Q`$. Let $`x\lt y`$ be consecutive elements of $`X`$ with $`y\ge x+2`$. The *cell* of $`(x,y)`$ consists of the graph $`H'=H[E'_{x+1}\cup\dots\cup E'_{y-1}]`$, the path-decomposition

```math
(E'_x\cap E'_{x+1},\;E'_{x+1},\;\dots,\;E'_{y-1},\;E'_{y-1}\cap E'_y)
```

of $`H'`$, and the set $`R'`$ of all vertices of $`N(Q)`$ that are strictly between $`x`$ and $`y`$.

**Lemma 6.** Suppose that every cell is a slab and has a filling. Take a node $`y_0`$ with bag $`\beta`$, and join it to the roots of the trees of these fillings. This gives a filling of $`\mathcal S`$ with root $`y_0`$.

*Proof.* Consider a cell, and let $`Q'`$ be the set $`Q`$ of this cell. A vertex of $`H'`$ in $`E_x`$ is also in $`E_{x+1}`$, since its interval contains an element of $`\{x+1,\dots,y-1\}`$. The same holds for $`E_y`$ and $`E_{y-1}`$. A vertex of $`H'`$ in a bag $`E_{x'}`$ with $`x'\in X`$ is in $`E_x\cup E_y`$. Hence $`Q'=V(H')\cap\beta`$.

Let $`u\in V(H)\setminus Q`$ and $`u\notin\beta`$. Then $`u`$ is in no bag $`E_x`$ with $`x\in X`$, so it is strictly between two consecutive elements of $`X`$. So it is in exactly one cell, and it is not in the set $`Q'`$ of this cell. This shows that we have a partition of $`V(H)\setminus Q`$. Let $`v`$ be a neighbour of $`u`$. Some bag contains both, so $`v\in Q\cup V(H')`$. If $`v\in Q`$, then $`u\in N(Q)\subseteq\beta`$, a contradiction. If $`v\in Q'`$, then $`v\in\beta`$, and $`u`$ is in the root bag of the filling of the cell. Otherwise $`u`$ and $`v`$ are both placed by the filling of the cell. So every edge is as required. Finally $`N(Q)\subseteq\beta`$. ∎

**Choice of $`X`$.** Put $`a_i=|E_i\cap E_0|`$ and $`b_i=|E_i\cap E_q|`$. The sequence $`a_i`$ is nonincreasing and $`b_i`$ is nondecreasing, because the sets $`E_i\cap E_0`$ and $`E_i\cap E_q`$ are monotone. Let $`X`$ contain $`0`$ and $`q`$ and the following elements.

1. For $`0\le s\le b`$, the least $`i`$ with $`a_i\lt t_s`$ and the greatest $`i`$ with $`b_i\lt t_s`$, if they exist. These are at most $`2(b+1)`$ elements.
2. For $`0\le s\lt b`$, let $`V_s`$ be the set of all $`v\in N(E_0)\setminus Q`$ such that $`t_s\le a_i\lt t_{s+1}`$ for all $`i`$ in the interval of $`v`$. Take the set $`Y`$ of Lemma 4 for $`V_s`$ and $`n=n_s`$, where

```math
n_0+1=2d,\quad n_1+1=4d,\quad n_2+1=2d,\quad n_s+1=\lceil 8d\,2^{-t_s/2}\rceil\ (s\ge3).
```

3. The set $`Y`$ of Lemma 4 for $`V=N(E_0)\setminus Q`$ and $`n=8d-1`$.
4. The same as in 2 and 3 with $`E_q`$ and $`b_i`$ in place of $`E_0`$ and $`a_i`$.
5. If $`R\ne\emptyset`$, the set $`Y`$ of Lemma 4 for $`V=N(R)\setminus Q`$ and $`n=4d-1`$.

Since $`\sum_{s\ge3}8\cdot2^{-t_s/2}\lt1`$, the numbers $`n_s`$ add up to less than $`9d`$. So $`X`$ has at most $`2(b+1)+18d+2(8d-1)=34d+2b`$ elements besides $`0`$ and $`q`$ if $`R=\emptyset`$, and at most $`38d+2b`$ in general. The bags $`E_0`$ and $`E_q`$ are contained in $`Q`$. Also $`|N(Q)|\le 2dm`$ if $`R=\emptyset`$, and $`|N(Q)|\le3dm`$ in general. Hence

```math
|\beta|\le(36d+2b)m\ \text{ if }R=\emptyset,\qquad |\beta|\le(41d+2b)m\ \text{ in general.}\tag{1}
```

**Lemma 7.** Suppose that $`R\neq\emptyset`$, or that $`E_i\cap(E_0\cup E_q)\ne\emptyset`$ for all $`i`$ with $`0\lt i\lt q`$. Then every cell $`\mathcal S'`$ is a slab with $`\Phi(\mathcal S')\le\Phi(\mathcal S)-1`$.

*Proof.* Consider the cell of $`(x,y)`$, and let $`I=\{x+1,\dots,y-1\}`$. Let $`w'`$ be the maximum size of its bags, so $`w'=\max_{i\in I}|E_i\setminus Q|`$. Let $`r=|R|`$ and $`r'=|R'|`$. By item 1, for each $`s\le b`$ either all $`i\in I`$ have $`a_i\ge t_s`$, or none has. So exactly one of the following holds for $`a`$. We say that $`a`$ has class $`-1`$ if $`a_i=0`$ for all $`i\in I`$, class $`s`$ with $`0\le s\lt b`$ if $`t_s\le a_i\lt t_{s+1}`$ for all $`i\in I`$, and class $`b`$ if $`a_i\ge t_b`$ for all $`i\in I`$. The class of $`b_i`$ is defined in the same way. Let $`s`$ be the larger one of the two classes.

*The number $`r'`$.* If $`X`$ contains the set $`Y`$ of Lemma 4 for some $`V`$ and $`n`$, then at most $`|V|/(n+1)`$ vertices of $`V`$ are strictly between $`x`$ and $`y`$, because no element of $`Y`$ is between $`x`$ and $`y`$. A vertex of $`R'`$ is in $`N(E_0)\setminus Q`$, in $`N(E_q)\setminus Q`$ or in $`N(R)\setminus Q`$, and it is strictly between $`x`$ and $`y`$.

- By item 5, at most $`dr/(4d)=r/4`$ vertices of $`N(R)\setminus Q`$ are strictly between $`x`$ and $`y`$.
- By item 3, at most $`dm/(8d)=m/8`$ vertices of $`N(E_0)\setminus Q`$ are strictly between $`x`$ and $`y`$.
- Let $`a`$ have class $`-1`$. Then there is no such vertex of $`N(E_0)\setminus Q`$. Indeed, let $`v`$ be strictly between $`x`$ and $`y`$ and adjacent to $`e\in E_0`$. Then $`e\in E_i\cap E_0`$ for some $`i\in I`$.
- Let $`a`$ have class $`s'`$ with $`0\le s'\lt b`$. All vertices of $`N(E_0)\setminus Q`$ strictly between $`x`$ and $`y`$ are in $`V_{s'}`$. Let $`p`$ be the least index with $`a_p\lt t_{s'+1}`$. Every vertex of $`V_{s'}`$ has a neighbour in some $`E_i\cap E_0`$ with $`i\ge p`$, and $`E_i\cap E_0\subseteq E_p\cap E_0`$. So $`|V_{s'}|\le d(t_{s'+1}-1)\lt d\,t_{s'+1}`$. By item 2, the number of vertices of $`V_{s'}`$ strictly between $`x`$ and $`y`$ is less than $`d\,t_{s'+1}/(n_{s'}+1)`$. This is at most $`1`$, $`1`$ and $`4`$ for $`s'=0,1,2`$, and at most $`2^{t_{s'}-3}`$ for $`s'\ge3`$. So the number is at most $`e_{s'}`$, where $`e_0=e_1=0`$, $`e_2=3`$ and $`e_{s'}=2^{t_{s'}-3}`$ for $`s'\ge3`$.

The same bounds hold for $`E_q`$. In all cases $`r'\le \frac r4+\frac m4\le\frac m2`$, so the cell is a slab.

*Class $`s=-1`$.* Then $`R\ne\emptyset`$, by the assumption of the lemma. We have $`w'\le w`$ and $`r'\le\lfloor r/4\rfloor`$ with $`r\ge1`$. So $`1+r'\le(1+r)/2`$. This is clear for $`r\le3`$, and for $`r\ge4`$ we use $`1+\frac r4\le\frac{1+r}2`$. Hence $`\Phi(\mathcal S')\le\Phi(\mathcal S)-1`$.

*Class $`0\le s\lt b`$.* Every bag $`E_i`$ with $`i\in I`$ has at least $`t_s`$ vertices in $`Q`$, so $`w'\le w-t_s`$. The numbers $`e_0,e_1,\dots`$ are nondecreasing, so

```math
1+r'\le1+\tfrac r4+2e_s\le 2^{t_s-1}(1+r).
```

For $`s=0,1`$ the second inequality is clear. For $`s=2`$ it is $`7+\frac r4\le8(1+r)`$. For $`s\ge3`$ it follows from $`1+2^{t_s-2}\le2^{t_s-1}`$. Hence $`\Phi(\mathcal S')\le A(w-t_s)+t_s-1+\log_2(1+r)\le\Phi(\mathcal S)-1`$, because $`A\ge1`$.

*Class $`s=b`$.* Now $`w'\le w-t_b`$ and $`1+r'\le1+m`$. Since $`At_b=t_b+\log_2(m+1)`$, we get $`\Phi(\mathcal S')\le Aw-t_b\le\Phi(\mathcal S)-1`$. ∎

## 3. Folding

*Proof of Proposition 3.* We use induction on $`\lfloor\Phi(\mathcal S)\rfloor`$. If $`w=0`$, then $`H`$ has no vertices, and one node with an empty bag is a filling. So let $`w\ge1`$. Then $`\Phi(\mathcal S)\ge A\ge1`$.

**Case 1: $`R\ne\emptyset`$.** Choose $`X`$ as in Section 2. By Lemma 7 and induction, every cell has a filling as in the proposition. Lemma 6 gives a filling of $`\mathcal S`$ with root $`y_0`$. The bag of $`y_0`$ is small enough by (1). If there are no cells, then $`\mathrm{pw}(T)=0`$. Otherwise $`\mathrm{pw}(T)\le1+\max\Phi(\mathcal S')\le\Phi(\mathcal S)`$ by Lemma 5 with the path $`P=y_0`$, where the maximum is over all cells.

**Case 2: $`R=\emptyset`$.** We follow the idea of Wood and fold the path-decomposition. Define indices $`0=z_0\lt z_1\lt\dots\lt z_t=q`$ as follows. If $`z_j\lt q`$ is defined, let $`i\gt z_j`$ be the least index with $`E_i\cap E_{z_j}=\emptyset`$. If this index exists and $`E_i\cap E_q=\emptyset`$ and $`i\lt q`$, then $`z_{j+1}=i`$. Otherwise $`z_{j+1}=q`$ and $`t=j+1`$.

(a) *If $`t\ge2`$, then the sets $`E_{z_0},\dots,E_{z_t}`$ are pairwise disjoint.* Consecutive sets among $`E_{z_0},\dots,E_{z_{t-1}}`$ are disjoint, and so all of them are pairwise disjoint, by the interval property. Those with index $`1,\dots,t-1`$ are disjoint from $`E_q`$ by construction. Since $`E_{z_1}\cap E_q=\emptyset`$ and $`E_{z_1}\cap E_0=\emptyset`$, also $`E_0\cap E_q=\emptyset`$.

(b) *If $`z_j\lt i\lt z_{j+1}`$, then $`E_i`$ meets $`E_{z_j}\cup E_{z_{j+1}}`$.* Let $`i'\gt z_j`$ be the least index with $`E_{i'}\cap E_{z_j}=\emptyset`$. If $`i'`$ does not exist or $`i\lt i'`$, then $`E_i`$ meets $`E_{z_j}`$. Otherwise $`z_{j+1}=q`$, and $`i'\le i\lt q`$ and $`E_{i'}\cap E_q\neq\emptyset`$. Hence $`E_i\cap E_q\ne\emptyset`$ by the interval property.

For $`0\le j\lt t`$ let $`\mathcal S_j`$ be the slab with bags $`E_{z_j},E_{z_j+1},\dots,E_{z_{j+1}}`$, the subgraph of $`H`$ induced by their union, and the empty set in place of $`R`$. Its set $`Q`$ is $`Q_j=E_{z_j}\cup E_{z_{j+1}}`$. By (b) the assumption of Lemma 7 holds for $`\mathcal S_j`$. Let $`\beta_j`$ be the set $`\beta`$ of $`\mathcal S_j`$ for the choice of $`X`$ in Section 2. By induction all cells of all $`\mathcal S_j`$ have fillings as in the proposition, since $`\Phi(\mathcal S_j)\le Aw=\Phi(\mathcal S)`$.

Let $`\lambda_j=\min(j,t-j)`$ for $`0\le j\le t`$, and $`\mu_j=\min(\lambda_j,\lambda_{j+1})`$ for $`0\le j\lt t`$. So $`\mu_j=\min(j,t-1-j)`$, and $`\lambda_j`$ and $`\lambda_{j+1}`$ are in $`\{\mu_j,\mu_j+1\}`$. Let $`P=(y_1,\dots,y_h)`$ be a path with $`h=\lceil t/2\rceil`$. The bag of $`y_i`$ is

```math
\bigcup_{j:\lambda_j=i}E_{z_j}\;\cup\bigcup_{j:\mu_j=i-1}\beta_j .
```

Join $`y_i`$ to the roots of the fillings of all cells of all $`\mathcal S_j`$ with $`\mu_j=i-1`$. Let $`T`$ be the resulting tree with root $`y_1`$.

*This is a filling.* We have $`Q=E_0\cup E_q`$. If $`t\ge2`$, then a vertex of $`E_0`$ is only in bags $`E_i`$ with $`i\lt z_1`$, and a vertex of $`E_q`$ is only in bags $`E_i`$ with $`i\gt z_{t-1}`$, by (a). A vertex in $`V(H)\setminus Q`$ is either in exactly one of the sets $`E_{z_1},\dots,E_{z_{t-1}}`$, or strictly between $`z_j`$ and $`z_{j+1}`$ for exactly one $`j`$. In the second case Lemma 6 for $`\mathcal S_j`$ shows that it is in exactly one of the bags belonging to $`\mathcal S_j`$, which are $`\beta_j`$ and the bags of the fillings of the cells of $`\mathcal S_j`$. All these bags consist of vertices that are strictly between $`z_j`$ and $`z_{j+1}`$. So the bags form a partition of $`V(H)\setminus Q`$.

Let $`uv`$ be an edge of $`H`$ with $`u\notin Q`$. Some bag $`E_i`$ contains $`u`$ and $`v`$, and $`z_j\le i\le z_{j+1}`$ for some $`j`$. By the interval property each of $`u`$ and $`v`$ is in $`Q_j`$ or strictly between $`z_j`$ and $`z_{j+1}`$.

- Let $`v\notin Q`$ and $`u,v\in Q_j`$. Then they are in the bags of $`y_{\lambda_j}`$ or $`y_{\lambda_{j+1}}`$, and these nodes are equal or adjacent.
- Let $`v\notin Q`$, $`v\in Q_j`$, and let $`u`$ be strictly between. Then $`u\in N(Q_j)\subseteq\beta_j`$, so $`u`$ is in the bag of $`y_{\mu_j+1}`$, and $`v`$ is in the bag of $`y_{\lambda_j}`$ or $`y_{\lambda_{j+1}}`$. These nodes are equal or adjacent. The same holds with $`u`$ and $`v`$ exchanged.
- Let $`u`$ and $`v`$ both be strictly between. Then we use Lemma 6 for $`\mathcal S_j`$.
- Let $`v\in Q`$. We have to show that $`u`$ is in the bag of $`y_1`$. Since $`v\in Q`$ is not strictly between $`z_j`$ and $`z_{j+1}`$, we have $`v\in Q_j`$. So $`j=0`$ or $`j=t-1`$, by (a) if $`t\ge2`$. Hence $`\mu_j=0`$. If $`u`$ is strictly between, then $`u\in N(Q_j)\subseteq\beta_j`$ is in the bag of $`y_1`$. Otherwise $`u\in Q_j\setminus Q`$. Then $`t\ge2`$ and $`u\in E_{z_1}`$ or $`u\in E_{z_{t-1}}`$, and $`\lambda_1=\lambda_{t-1}=1`$.

*The bounds.* For every $`i`$ there are at most two $`j`$ with $`\lambda_j=i`$ and at most two $`j`$ with $`\mu_j=i-1`$. So by (1) the bag of $`y_i`$ has at most $`2m+2(36d+2b)m\le(74d+4b)m`$ vertices. The components of $`T-V(P)`$ are the trees of the fillings of the cells. If there are none, then $`T=P`$ and $`\mathrm{pw}(T)\le1\le\Phi(\mathcal S)`$. Otherwise Lemma 5 and Lemma 7 give $`\mathrm{pw}(T)\le1+\max\Phi(\mathcal S')\le\Phi(\mathcal S)`$. ∎

This proves Theorem 1. The bound $`(74d+4b)m`$ is at most $`74(d+b)(k+1)`$.

## 4. The lower bound

For $`k\ge4`$ and $`d\ge2k`$ a lower bound $`\Omega(kd)`$ follows from an [example of Wood from 2006](https://arxiv.org/pdf/math/0602507#page=5) (Lemma 4 there). It was made for treewidth, but its pathwidth is also at most $`k`$. We give a different example that works for all $`k,d\ge3`$.

We use the following well-known fact. There is a constant $`\eta\in(0,1]`$ such that for every even $`a\ge2`$ there is a connected graph $`F`$ with vertex set $`\{0,\dots,a-1\}`$ and maximum degree at most $`3`$ such that for every $`S\subseteq V(F)`$ at least $`\eta\min(|S|,a-|S|)`$ edges of $`F`$ have exactly one end in $`S`$. For large $`a`$ one can take a random cubic graph ([Bollobás 1988](https://doi.org/10.1016/S0195-6698(88)80014-3)). For the finitely many other values any connected cubic graph will do, and $`K_2`$ for $`a=2`$.

Let $`k\ge3`$ and $`a=2\lfloor(k+1)/4\rfloor`$. Then $`a\ge2`$ is even, $`2a-1\le k`$ and $`a\ge(k+1)/4`$. We also use that for every assignment of nonnegative weights to the nodes of a tree there is a node $`x`$ such that every component of $`T-x`$ has at most half of the total weight.

**The case $`d=3`$.** The graph $`F`$ has $`a\le k+1`$ vertices, so its pathwidth is at most $`k`$. Consider a $`T`$-partition of $`F`$ of width $`W`$. We show $`W\ge\eta a/12`$. We may assume $`W\lt a/8`$. Choose a node $`x`$ such that every component of $`T-x`$ has at most $`a/2`$ vertices of $`F`$ in its bags. The components have more than $`7a/8`$ vertices together. If one of them has at least $`a/4`$ vertices, let $`U`$ be this set of vertices. Otherwise add components one after another until there are at least $`a/4`$ vertices. In both cases we get a set $`U`$ with $`a/4\le|U|\le a/2`$ such that every edge of $`F`$ with exactly one end in $`U`$ has its other end in $`B_x`$. So $`3W\ge\eta a/4`$.

**The graph for $`d\ge4`$.** Let $`N=2d+ad^2+1`$. For $`0\le r\lt a`$ put $`\sigma_r=\lfloor rd/a\rfloor\in\{0,\dots,d-1\}`$. The graph $`G`$ has a vertex $`(r,j)`$ for every *row* $`r\in\{0,\dots,a-1\}`$ and every *column* $`j\in\{1,\dots,N\}`$. In every column we put a copy of $`F`$. So $`(r,j)`$ and $`(r',j)`$ are adjacent if and only if $`rr'\in E(F)`$. For every row $`r`$ and every integer $`i`$ let $`I_{r,i}`$ be the set of all $`j\in\{1,\dots,N\}`$ with $`id+\sigma_r\lt j\le(i+1)d+\sigma_r`$. If this set is not empty, then $`G`$ has another vertex $`M_{r,i}`$, called a *hub*, that is adjacent to all $`(r,j)`$ with $`j\in I_{r,i}`$. So every vertex $`(r,j)`$ is adjacent to exactly one hub. We denote it by $`M(r,j)`$.

Hubs have degree at most $`d`$, and the other vertices have degree at most $`4\le d`$. The sets

```math
K_j=\{(r,j):0\le r\lt a\}\cup\{M(r,j):0\le r\lt a\}\qquad(1\le j\le N)
```

are the bags of a path-decomposition of $`G`$ with $`2a`$ vertices in every bag. So $`\mathrm{pw}(G)\le2a-1\le k`$.

**Lemma 8.** Let $`1\le D\le d`$. For any $`D`$ cyclically consecutive residues modulo $`d`$, there are at most $`\lceil Da/d\rceil`$ rows $`r`$ such that $`\sigma_r`$ is congruent to one of them.

*Proof.* Put $`\varphi(r)=\lfloor rd/a\rfloor`$ for all integers $`r`$. Then $`\varphi(r+a)=\varphi(r)+d`$. Let the residues be those of $`u,\dots,u+D-1`$. For every such row $`r`$ there is an integer $`r'\equiv r\pmod a`$ with $`u\le\varphi(r')\le u+D-1`$, that is, with $`r'\in[ua/d,(u+D)a/d)`$. A half-open interval of length $`Da/d`$ contains at most $`\lceil Da/d\rceil`$ integers. ∎

We say that row $`r`$ *switches* between $`j`$ and $`j+1`$ if $`M(r,j)\neq M(r,j+1)`$. This holds if and only if $`j\equiv\sigma_r\pmod d`$.

**Proposition 9.** $`\mathrm{tpw}(G)\ge\eta^2ad/2304`$.

*Proof.* Consider a $`T`$-partition of $`G`$ of width $`W`$. We may assume $`W\le ad`$. Let $`J_0=\{d+1,\dots,N-d\}`$. This set has $`ad^2+1`$ elements. The weight of a hub is the number of its neighbours $`(r,j)`$ with $`j\in J_0`$. The total weight is $`a|J_0|`$. Choose a node $`x`$ such that in every component of $`T-x`$ the bags contain hubs of total weight at most $`a|J_0|/2`$. Let $`Z=B_x`$.

Every vertex is in at most $`d`$ of the sets $`K_j`$. Since $`d|Z|\le dW\lt|J_0|`$, there is some $`j_1\in J_0`$ with $`K_{j_1}\cap Z=\emptyset`$. The graph $`G[K_{j_1}]`$ is connected, so $`K_{j_1}`$ is contained in the set $`C`$ of all vertices in the bags of one component $`T'`$ of $`T-x`$. There are no edges between $`C`$ and $`V(G)\setminus(C\cup Z)`$. The vertices of $`C`$ with a neighbour in $`Z`$ are all in the bag of the neighbour of $`x`$ in $`T'`$. Hence

```math
|Z|\le W,\qquad |C\cap N(Z)|\le W.\tag{2}
```

For a column $`j`$ let $`S_j=\{r:M(r,j)\in C\}`$. Then $`|S_{j_1}|=a`$, and $`\sum_{j\in J_0}|S_j|`$ is the total weight of the hubs in $`C`$, which is at most $`a|J_0|/2`$. So some $`j_2\in J_0`$ has $`|S_{j_2}|\le a/2`$. Go from $`j_1`$ to $`j_2`$ in steps of one column, and let $`j_0`$ be the first column with $`|S_{j_0}|\le3a/4`$. In every step at most $`\lceil a/d\rceil`$ rows switch, by Lemma 8 with $`D=1`$. So $`|S_{j_0}|\gt\frac{3a}4-\lceil\frac ad\rceil`$. We claim that $`|S_{j_0}|\ge a/4`$. If $`a\le d`$, then $`|S_{j_0}|\gt\frac{3a}4-1`$. This gives $`|S_{j_0}|\ge1`$ for $`a=2`$, and $`\frac{3a}4-1\ge\frac a4`$ for $`a\ge4`$. If $`a\gt d\ge4`$, then $`\frac{3a}4-\lceil\frac ad\rceil\ge\frac{3a}4-\frac a4-1\ge\frac a4`$. Put $`S=S_{j_0}`$. So

```math
\tfrac a4\le|S|\le\tfrac{3a}4,\ \text{ and at least }\tfrac{\eta a}4\text{ edges of }F\text{ have exactly one end in }S.
```

Let $`\delta=\eta/48`$ and $`L=\lceil\delta d\rceil`$. Consider the two sets of columns $`\{j_0,\dots,j_0+L-1\}`$ and $`\{j_0-L+1,\dots,j_0\}`$. Both are contained in $`\{1,\dots,N\}`$. If $`L=1`$, then each set has only one column, so no row switches inside it, and we let $`J`$ be either of them. Now let $`L\ge2`$. A row that switches inside the first or the second set has $`\sigma_r`$ congruent to one of the $`2(L-1)`$ consecutive numbers $`j_0-L+1,\dots,j_0+L-2`$. Here $`1\le2(L-1)\lt2\delta d\lt d`$. By Lemma 8 at most $`\lceil2\delta a\rceil`$ rows switch in one of the two sets, and no row switches in both. So in one of them, which we call $`J`$, at most $`\lfloor\frac12\lceil2\delta a\rceil\rfloor\le2\delta a`$ rows switch. (If $`2\delta a\le1`$, then this number is $`0`$. Otherwise it is at most $`\frac12(2\delta a+1)\le2\delta a`$.) In both cases at most $`2\delta a`$ rows switch inside $`J`$, and at most $`6\delta a=\eta a/8`$ edges of $`F`$ have an end in such a row. So there is a set $`\mathcal E`$ of at least $`\eta a/8`$ edges $`rr'`$ of $`F`$ with $`r\in S`$ and $`r'\notin S`$ such that $`r`$ and $`r'`$ do not switch inside $`J`$.

Let $`rr'\in\mathcal E`$ with $`r\in S`$, and let $`j\in J`$. Then $`M(r,j)=M(r,j_0)\in C`$ and $`M(r',j)=M(r',j_0)\notin C`$. The vertex $`(r,j)`$ is adjacent to a vertex of $`C`$, so it is in $`C\cup Z`$. If it is in $`C`$, then its neighbour $`(r',j)`$ is in $`C\cup Z`$. If $`(r',j)\in C`$, then its neighbour $`M(r',j)`$ is in $`C\cup Z`$ and so in $`Z`$, which means that $`(r',j)\in C\cap N(Z)`$. In all cases one of $`(r,j)`$ and $`(r',j)`$ is in $`Z\cup(C\cap N(Z))`$. Every vertex of $`G`$ occurs in this way for at most $`3`$ pairs in $`\mathcal E\times J`$, because $`F`$ has maximum degree at most $`3`$. By (2) we get

```math
6W\ge3\,|Z\cup(C\cap N(Z))|\ge|\mathcal E|\,|J|\ge\frac{\eta a}8\cdot\delta d=\frac{\eta^2ad}{384}.
```

So $`W\ge\eta^2ad/2304`$. ∎

Since $`a\ge(k+1)/4`$, this proves Theorem 2 with $`c=\eta^2/9216`$, also for $`d=3`$. The assumption $`d\ge3`$ is necessary, because a graph with maximum degree at most $`2`$ has tree-partition-width at most $`2`$. Graphs with pathwidth at most $`1`$ are forests and have tree-partition-width $`1`$. For $`k=2`$ we do not determine the best bound.

Theorem 2 also holds with pathwidth exactly $`k`$ and maximum degree exactly $`d`$. For this, add two disjoint components to the graph, namely a star $`K_{1,d}`$ and a tree of maximum degree at most $`3`$ with pathwidth $`k`$. Such a tree is obtained from a sufficiently deep binary tree by deleting leaves, since deleting one vertex decreases the pathwidth by at most one.
