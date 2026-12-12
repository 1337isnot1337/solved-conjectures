# A degree bound for graphs without a four-clique or Moser spindle

[Tracking issue 925](https://github.com/1337isnot1337/solved-conjectures/issues/925) · [Erdős problem 813](https://www.erdosproblems.com/813) · [Proof checks and sources](TWO-THRESHOLDS-AUDIT.md) · [Exact checks](check_two_thresholds.py)

**Partial result, 12 December 2026.** A diamond consists of an edge with two common neighbors, called its tips. Write $`H_7`$ for two diamonds sharing just one tip, together with an edge between the two remaining tips. All forbidden copies in this note are ordinary subgraphs. Let $`h(n)`$ be the minimum clique number of an $`n`$-vertex graph in which every seven vertices contain a triangle.

**Theorem.** Every nonempty finite simple graph $`G`$ containing neither $`K_4`$ nor $`H_7`$ has average degree

```math
\overline d(G) \ll \alpha(G)^{18/13}.
```

Consequently $`h(n)\gg n^{13/31}`$. The constants are absolute. The question of an **upper** bound $`h(n)\ll n^{1/2-c}`$ for some fixed $`c>0`$ remains open.

[Bucić and Sudakov](https://doi.org/10.1007/s00493-023-00023-w) prove the exponent $`5/12-o(1)`$ and introduce the neighborhood expansion, extending vertices and grid argument used here. Daniil Demin’s [11 December preprint](https://doi.org/10.5281/zenodo.25079451) reports $`23/55`$ up to a logarithmic loss. We use its ideas of sampling within rows, counting triples of tips and feeding a triangle count back into a diamond count. The exponent gain over $`23/55`$ is $`2/1705`$.

The main change is to select neighbors twice. In one selection we keep the maximum degrees inside the selected neighborhoods under control. In the other we discard very few neighbors. The first bounds the contribution of edges with many common selected neighbors. The second ensures that, when counting two tips, the original center usually counts as a third selected tip. The two kinds of tips can then be counted together. We sum over unequal row lengths throughout, which avoids a logarithmic loss.

## 1. Selections and extending vertices

Write $`A=\alpha(G)`$, $`n=|V(G)|`$ and $`q=A^{1/13}`$. All neighborhoods are open. Every neighborhood induces a triangle-free graph. For any edge $`uw`$, its common neighbors form an independent set, so the maximum degree in a neighborhood is at most $`A`$. Greedy coloring gives $`|N(v)|\le A(A+1)`$. This also takes care of bounded $`q`$ in the theorem.

A selection assigns to each $`u`$ an arbitrary subset $`X_u\subseteq N(u)`$. Membership need not be symmetric. Say that the selection expands by $`r\ge4`$ if, for every independent set $`J\subseteq X_u`$,

```math
|N(J)\cap X_u|\ge r |J|.
```

One can impose this condition on any given selection by deleting at most $`(r+1)A`$ vertices per neighborhood. In the original selected neighborhood take an independent set $`J`$ of largest size violating the condition, if one exists. Delete it and its neighbors there. A violation in the remainder would give a larger violation on taking its union with $`J`$.

Use the quantities

```math
M(X)=\frac1n\sum_u e(G[X_u]),\qquad
t_X(uv)=|X_u\cap X_v|,\qquad
T_k(X)=\frac1n\sum_{uv\in E(G)}t_X(uv)^k .
```

Each edge in the last sum occurs once. The moments count ordered tuples with repetition. We shall also use mixed moments from two different selections.

Fix a center $`v`$. For $`z\ne v`$ let $`F_z`$ be the graph of all edges in $`N(v)\cap N(z)`$. If $`F_z`$ has an edge we call $`z`$ an extender of $`v`$. It is nonadjacent to $`v`$ by the four-clique exclusion. Adjacent extenders cannot have disjoint supporting edges, one in each of their graphs $`F_z`$, since these edges would supply the two cores of a spindle.

We recall the partition in Bucić–Sudakov, Lemma 2.4 and Corollary 2.5.

- Put extenders with at most four supporting edges in $`L_v`$.
- Among the rest let $`I_v`$ consist of the isolated vertices of the graph they induce. In particular $`|I_v|\le A`$.
- For every remaining extender, all its supporting edges form a star. Group these vertices in sets $`C_a`$ by their star center $`a\in N(v)`$. There are no edges between different groups.

Indeed, if two adjacent extenders have at least five supporting edges each, two disjoint supports for one would leave at most four possibilities for the other. A pairwise intersecting family of at least five edges in the triangle-free graph on $`N(v)`$ is a star. All supports of the other extender must contain its center. In particular $`\sum_a\alpha(G[C_a])\le A`$.

### Assigning extenders to edges

For each $`u\in N(v)`$ choose a set $`W_u\subseteq X_u\cap N(v)`$. The set $`W_u`$ is independent since $`u,v`$ are adjacent. For every $`w\in W_u`$ assign
$`p=\lfloor r\rfloor-1`$ distinct extenders $`z\in X_u\cap N(w)`$, with the assignments disjoint for different $`w`$ in the same row $`u`$. This is possible by Hall's theorem applied to $`p`$ copies of each $`w`$. Every nonempty subset $`J\subseteq W_u`$ has at least $`r|J|-1\ge p|J|`$ neighbors in $`X_u\setminus\{v\}`$. Each assigned vertex has supporting edge $`uw`$. We call the assignments to the ordered pair $`(u,w)`$ a cell. In particular $`r/2\le p\le r`$.

**At most $`O(A^2)`$ assignments at a fixed center lie outside $`I_v`$.** To see this, split the ordered pairs into $`O(A)`$ matchings. This follows by greedy edge coloring since each vertex in $`N(v)`$ is incident to at most $`2A`$ ordered pairs. Within one matching the assigned vertices form an independent set. The vertices in a cell are common neighbors of an edge, and different cells have disjoint supporting edges. Each vertex of $`L_v`$ occurs at most four times in the matching and each vertex of any $`C_a`$ at most once. This proves the bound.

## 2. Counting tips at a center

For $`S_v\subseteq N(v)`$ put $`b_{vu}=|I_v\cap X_u|`$ for $`u\in S_v`$. Use only these rows in the assignment above. Disjointness within a row gives

```math
r\sum_{u\in S_v}|W_u| \ll A^2+\sum_{u\in S_v} b_{vu}.
```

For $`k\in\{1,2,3\}`$ and a $`k`$-subset $`P\subseteq I_v`$, put
$`S_{v,P}=\{u\in S_v:P\subseteq X_u\}`$ and

```math
Z_k=\frac1n\sum_v\sum_{P\in\binom{I_v}{k}} e(G[S_{v,P}]).
```

The total of $`|S_{v,P}|`$ over these indices is $`\sum_v\sum_{u\in S_v}\binom{b_{vu}}k`$, where the sum ranges over all centers and their chosen rows. Any $`m`$ vertices of $`G`$ span at least $`m^2/(2A)-m/2`$ edges by Turán's bound. Thus $`m\le 2A+2\sqrt{A e}`$ for a set spanning $`e`$ edges. Summing and applying Cauchy–Schwarz to at most $`n A^k`$ indices gives

```math
\frac1n\sum_v\sum_{u\in S_v}\binom{b_{vu}}k
\ll A^{k+1}+\sqrt{A^{k+1} Z_k}.
```

An edge $`u u'`$ counted in this sum of edge counts has $`v\in N(u)\cap N(u')`$ and $`P\subseteq X_u\cap X_{u'}`$. Hence $`Z_k\le A T_k(X)`$. If each row $`u\in S_v`$ satisfies $`v\in Y_u`$ for another selection $`Y`$, we have the sharper estimate

```math
Z_k\le \frac1n\sum_{e\in E(G)} t_X(e)^k t_Y(e).
```

In particular, take $`k=1`$, $`S_v=\{u:v\in X_u\}`$ and $`W_u=X_u\cap N(v)`$. Each edge inside $`X_u`$ contributes twice to the total number of cells, once for each choice of its endpoint $`v`$. Using $`Y=X`$ gives

```math
r M(X)\ll A^2+A\sqrt{T_2(X)}. \qquad (1)
```

For later use, let $`\mathcal D`$ be any collection of ordered adjacent pairs $`(v,u)`$ such that $`t_X(uv)\le 20A/r`$. Use these rows and take $`W_u=X_v\cap X_u`$. For $`k=2,3`$ we have

```math
\frac{r^k}{n}\sum_{(v,u)\in\mathcal D}t_X(uv)^k
\ll A^{k+1}+\sqrt{A^{k+1}Z_k}. \qquad (2)
```

Indeed, write $`a_{vu}`$ for the number of assigned extenders outside $`I_v`$ in this row. Then $`\sum_{u\in S_v} a_{vu}\ll A^2`$ and $`p t_X(uv)\le a_{vu}+b_{vu}`$. Each $`a_{vu}\le 20A`$, so $`\sum_{u\in S_v}a_{vu}^k\ll A^{k+1}`$. For the other term use $`b^k\ll b+\binom b k`$ for nonnegative integers $`b`$ and $`\sum_{u\in S_v} b_{vu}\le |N(v)| A\ll A^3`$. This proves (2) with the same choices of rows in $`Z_k`$.

## 3. A bound at a single center

Suppose every graph $`G[X_u]`$ has maximum degree at most $`D`$, where $`D\ge r`$. For each fixed $`v`$ we claim

```math
\sum_{\substack{u\in N(v)\\ t_X(uv)>20A/r}}
 t_X(uv)^2 \ll \frac{A^2 D}{r}. \qquad (3)
```

Use only the indicated rows and again take $`W_u=X_u\cap X_v`$. Write $`t_u=|W_u|`$. The row has $`p t_u>10A`$ distinct assigned vertices. At most $`A`$ belong to $`I_v`$. Among the vertices of $`C_a`$ assigned to a cell $`(u,w)`$, the center $`a`$ is either $`u`$ or $`w`$. The second possibility costs at most $`A`$ assignments over the row, since each cell is independent, the columns $`w`$ are distinct, and $`\sum_a\alpha(G[C_a])\le A`$.

Thus at least half the row lies in $`C_u\cup L_v`$. If $`c_u`$ vertices of the row lie in $`C_u`$, they belong to $`X_u`$ and admit an independent subset of size at least $`c_u/(D+1)`$. Different such rows have no edges between these subsets. Therefore

```math
\sum_u c_u\le (D+1)A,\qquad
\sum_u c_u^2\le r A\sum_u c_u\ll r A^2 D.
```

It remains to bound the sum of squared row lengths for the assignments in $`L_v`$. A vertex can occur at most eight times, since there are at most four supporting edges and two orientations. Keep one occurrence per vertex, chosen uniformly and independently. Also color the vertices of $`N(v)`$ red or blue independently and fairly, keeping cells only when $`u`$ is red and $`w`$ is blue. Every assignment survives with probability at least $`1/32`$. By Jensen's inequality the expected sum of squared row lengths after these operations is at least $`1/1024`$ times the original one. It suffices to bound the sum for every resulting array.

Write $`a_{uw}`$ for the remaining cell sizes, $`m_w=\sum_u a_{uw}`$ for column sizes. The vertices are now distinct. Edges between different cells are possible only within a row or within a column, because disjoint supporting edges exclude adjacency and the two index sets have different colors. The maximum degree inside a row is at most $`D`$. Each column lies in $`N(w)`$ and induces a triangle-free graph.

Sample every vertex independently with probability $`1/(2D)`$. Retain a sampled vertex if it has no sampled neighbor in its row. Its retention probability lies between $`1/(4D)`$ and $`1/(2D)`$ by the union bound. Put $`U_w`$ equal to the retained size of column $`w`$ and $`\mu_w=\mathbb E U_w`$. Then

```math
\mu_w\asymp m_w/D,\qquad
\mathbb E U_w^2\ll \mu_w+\mu_w^2 .
```

For the second inequality one can simply dominate $`U_w`$ by the initial binomial sample in that column. A triangle-free graph on $`m`$ vertices has an independent set of size at least $`\sqrt m/2`$ by taking a neighborhood or using greedy coloring. There are no edges between different retained columns. For nonempty columns, Hölder gives $`\mathbb E\sqrt{U_w}\ge\mu_w^{3/2}/\sqrt{\mathbb E U_w^2}`$. Consequently

```math
\sum_{w:m_w\le D}\frac{m_w}{D}
+\sum_{w:m_w>D}\sqrt{\frac{m_w}{D}}\ll A .
```

For the columns of size at most $`D`$, the total size is $`O(AD)`$ and each row has size at most $`r A`$. Their sum of squared row lengths is $`O(r A^2 D)`$. For the other columns, use the Euclidean triangle inequality on their column vectors. Since $`a_{uw}\le r`$,

```math
\sum_u\left(\sum_{w:m_w>D}a_{uw}\right)^2
\le\left(\sum_{w:m_w>D}\sqrt{\sum_u a_{uw}^2}\right)^2
\le r\left(\sum_{w:m_w>D}\sqrt{m_w}\right)^2
\ll r A^2 D .
```

Combining the two parts bounds the original sum of squared row lengths in $`L_v`$. Adding the $`C_u`$ bound and dividing by $`p^2\asymp r^2`$ proves (3). This argument uses the sampling idea of Demin's Lemma RS. The column vector estimate is what allows rows of different lengths in (3).

## 4. Two thresholds

For a selection of expansion $`r`$ call an edge large for that selection when $`t_X(e)>20A/r`$. Let $`R(X)`$ be the part of $`T_2(X)`$ on large edges. By (3),

```math
R(X)\ll A^2 D/r .
```

Fix once and for all a selection $`Y`$ obtained by imposing expansion $`q^3`$ on the full neighborhoods. Since they have maximum degree at most $`A`$,

```math
R(Y)\ll q^{36},\qquad |N(u)\setminus Y_u|\ll q^{16}.
\qquad (4)
```

Consider parameters $`B,H\ge 1`$ with $`r=q^5/B\ge4`$. Suppose $`X`$ expands by $`r`$ and all $`G[X_u]`$ have maximum degree at most $`q^5 B H`$. Our goal is the estimate

```math
M(X)\ll q^{23} B^3 H^{1/2}. \qquad (5)
```

Write $`T=T_2(X)`$. The large edges satisfy

```math
R(X)\ll q^{26} B^2 H,\qquad
\frac1n\sum_{e\ {\rm large\ for}\ X} t_X(e)^3
\le A R(X)\ll q^{39} B^2 H .
\qquad (6)
```

### Three tips control the cost of discarding centers

Let $`U`$ be the part of $`T_3(X)`$ on edges that are not large for $`X`$. Apply (2) to both orientations of these edges, with $`k=3`$ and $`Z_3\le A T_3(X)`$. Then

```math
r^3 U\ll A^4 + A^{5/2}\sqrt{U+A R(X)} .
```

Dividing by $`r^3`$ and using (6) gives

```math
U\ll q^{37}B^3 + q^{35/2}B^3\sqrt U + q^{37} B^4 H^{1/2}.
```

Absorb the middle term by the quadratic inequality, at a cost $`O(q^{35} B^6)`$. Thus $`U\ll q^{37} B^6 H^{1/2}`$. Among these ordered pairs discard $`(v,u)`$ if $`v\notin Y_u`$. By (4) and Hölder the discarded square sum, divided by $`n`$, is at most

```math
O\left(q^{16/3} U^{2/3}\right)
\ll q^{30} B^4 H^{1/3}.
\qquad (7)
```

### Two tips and a retained center

Let $`V`$ be the square sum divided by $`n`$ on the remaining ordered pairs. Use (2) with $`k=2`$. Now $`v\in Y_u`$ at every chosen row, so we may use the mixed estimate

```math
r^2 V\ll A^3 + A^{3/2}\sqrt J,\qquad
J=\frac1n\sum_e t_X(e)^2 t_Y(e).
```

The sum defining $`J`$ runs over all edges, including ones that are large for $`X`$. Split off these edges first. For the rest, separate those large for $`Y`$ from the others. On edges large only for $`Y`$, bound one factor $`t_X(e)`$ by $`20 q^8 B`$ and use Cauchy–Schwarz on the two remaining factors. Equations (4) and (6) give

```math
\begin{aligned}
J &\ll A R(X)+ q^{10}T + q^8 B\sqrt{T R(Y)}
  \\ &\ll q^{39} B^2 H + q^{10} T + q^{26} B\sqrt T .
\end{aligned}
```

Consequently

```math
V\ll q^{29} B^3 H^{1/2}
+q^{29/2} B^2 T^{1/2}
+q^{45/2} B^{5/2} T^{1/4}.
```

Adding (6), (7) and this estimate bounds $`T`$ because both orientations were initially included. The terms involving $`T^{1/2}`$ and $`T^{1/4}`$ cost $`O(q^{29} B^4)`$ and $`O(q^{30} B^{10/3})`$ respectively after absorption by Young's inequality. We obtain

```math
T\ll q^{30} B^4 H.
```

Substituting into (1) proves (5).

## 5. Choosing the first selection

It remains to arrange both the expansion and the degree bound needed in (5). Start with all neighborhoods. At any stage let $`X^{\rm old}`$ be the current selection and put

```math
H=\max\{1,M(X^{\rm old})/q^{23}\}.
```

Take $`k=\lceil\log_2\log q\rceil`$ for sufficiently large $`q`$. Use parameters $`B=2^{k-1},2^{k-2},\ldots,2,1`$ in that order. In particular $`q^5/B\ge4`$ throughout. At each step perform the following operations.

1. In each current neighborhood delete all vertices whose degree within it exceeds $`q^5 B H`$. This costs at most $`2n M(X^{\rm old})/(q^5 B H)\le 2n q^{18}/B`$ memberships in total.
2. Impose expansion $`q^5/B`$ on the remaining sets as in Section 1. This costs $`O(n q^{18}/B)`$ further memberships. Vertex deletion cannot raise the maximum degree in a selected neighborhood.

Applying (5) to the new selection gives $`H_{\rm new}\le C B^3 H^{1/2}`$ for an absolute $`C\ge1`$. Initially $`H\ll q^{16}`$ since each full neighborhood has size at most $`A(A+1)`$ and maximum degree at most $`A`$. At the end,

```math
\log H_{\rm final}
\le 2^{-k}\log H_{\rm initial}
+\sum_{j=0}^{k-1}2^{-j}(\log C+3j\log 2)
\ll 1 .
```

The total membership cost of all steps is $`O(n q^{18})`$ by the geometric sum of the reciprocals of $`B`$. In the final selection every retained vertex in each set has degree at least $`q^5`$ within that set, by expansion of singletons. Thus the number of remaining memberships is at most $`2n M(X^{\rm final})/q^5\ll n q^{18}`$. Originally there were $`n\overline d(G)`$ memberships. This proves the theorem.

## 6. The seven-vertex condition

Take the complement $`G`$ of a graph in the definition of $`h(n)`$. Every seven vertices in $`G`$ contain an independent triple. This excludes $`H_7`$ because that graph has independence number two. Indeed, taking the shared tip excludes the two cores and allows at most one other tip. Without the shared tip the vertices lie in two triangles.

If $`G`$ has a four-clique, the graph outside it is triangle-free, since a triangle there together with the clique would violate the seven-vertex condition. Hence $`\alpha(G)\gg\sqrt n`$ for large $`n`$ in this case. Otherwise the theorem and the independent set bound in terms of average degree give

```math
n\le\alpha(G)(1+\overline d(G))\ll \alpha(G)^{31/13}.
```

This gives the claimed clique bound in the original graph. It leaves a gap between $`13/31`$ and $`1/2`$.
