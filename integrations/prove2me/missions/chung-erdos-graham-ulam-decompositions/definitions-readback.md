# Graph families and common decompositions

Write $`\mathbb N=\{0,1,2,\ldots\}`$ and $`V_t=\{0,\ldots,t-1\}`$ for each $t\in\mathbb N$, with $V_0=\varnothing$. For each $n\in\mathbb N$, let $\mathcal G_n$ be the set of undirected simple graphs on the fixed labeled vertex set $V_n$. The edge set $E(G)$ consists of unordered pairs of distinct vertices. A family $F\subseteq\mathcal G_n$ is a set, so distinct labelings with different edge sets count separately even if the graphs are isomorphic. All graph and family cardinalities below are finite.

## Graphs with a given number of edges

For every $n,m\in\mathbb N$, `graphsWithEdges` is the set

```math
\mathcal G_{n,m}=\{G\in\mathcal G_n:|E(G)|=m\}.
```

It is empty for $m>\binom n2$. For $m=0$ it consists of the unique edgeless graph on $V_n$, including when $n=0$ or $n=1$.

## Common piece counts

For every $n\in\mathbb N$ and every $F\subseteq\mathcal G_n$, `commonPieceCounts` is the set $C(F)$ of all $r\in\mathbb N$ satisfying the following condition.

There exists an indexed family $`(H_i)_{i\in V_r}`$ of graphs in $\mathcal G_n$ such that $E(H_i)\ne\varnothing$ for every $i\in V_r$ and such that for every $G\in F$ there exists an indexed family $`(P_i)_{i\in V_r}`$ of graphs in $\mathcal G_n$ satisfying all three requirements.

1. $`\displaystyle\bigcup_{i\in V_r}E(P_i)=E(G)`$.
2. For all $i,j\in V_r$ with $i\ne j$, $`E(P_i)\cap E(P_j)=\varnothing`$.
3. For each $i\in V_r$ there exists a bijection $`f_i:V_n\to V_n`$ such that for every $u,v\in V_n$, vertices $u,v$ are adjacent in $P_i$ if and only if $`f_i(u),f_i(v)`$ are adjacent in $H_i$.

The same $H_i$ serve the whole family. The $P_i$ may depend on $G$, and each bijection may depend on both $G$ and $i$. All graphs retain all $n$ vertices, including isolated vertices. Pieces may share vertices and need not be connected. The $H_i$ may repeat, and their edge sets need not be disjoint.

For $r=0$ the union is empty and the conditions on individual indices and pairs are vacuous. Thus $0\in C(F)$ exactly when every member of $F$ is edgeless. If $F=\varnothing$, the only requirement is the existence of the $H_i$, so $C(F)=\mathbb N$ for $n\ge 2$ and $`C(F)=\{0\}`$ for $n\le 1$.

For nonempty $F$, every admissible $r$ gives every $G\in F$ the same edge count $`\sum_{i\in V_r}|E(H_i)|`$. Hence unequal edge counts give $C(F)=\varnothing$. If the common edge count is $m$, then $m\in C(F)$ by using one piece per edge, with the empty decomposition for $m=0$. For $m=0$ the only count is $0$, and for $m>0$ every count lies between $1$ and $m$ inclusive.

## Minima over families of a specified size

For every $n,k\in\mathbb N$, `kGraphMinima` is the set of all $r\in\mathbb N$ for which there exist $m\in\mathbb N$ and $F\subseteq\mathcal G_{n,m}$ with $|F|=k$ such that

```math
r\in C(F)\quad\text{and}\quad \forall s\in C(F),\ r\le s.
```

Each qualifying family contributes its own least count. For $k=0$ the empty family contributes $0$, so the set is $`\{0\}`$. If no $m$ admits $k$ distinct graphs, the set is empty.

## Minima over entire edge-count classes

For every $n\in\mathbb N$, `fullFamilyMinima` is the set of all $r\in\mathbb N$ for which there exists $m\in\mathbb N$ with $\mathcal G_{n,m}\ne\varnothing$ such that

```math
r\in C(\mathcal G_{n,m})\quad\text{and}\quad
\forall s\in C(\mathcal G_{n,m}),\ r\le s.
```

The family here contains every graph with exactly $m$ edges. The class for $m=0$ contributes $0$. For $n\le 1$ it is the only nonempty class, so the set of minima is $`\{0\}`$.

## Numerical function

For each $n\in\mathbb N$, `familyValue` is

```math
v(n)=\max\left\{0,\left\lfloor\frac{3n-1-\sqrt{n-1}}{4}\right\rfloor\right\}.
```

All arithmetic inside the floor is real. The real square root is taken to be zero on negative inputs, and the natural-number floor returns zero on negative inputs. In particular $v(0)=v(1)=0$.
