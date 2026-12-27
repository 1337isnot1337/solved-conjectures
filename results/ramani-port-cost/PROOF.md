# The minimum cost of graph-constrained port arrays

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3275)

[Ramani's Problem 10.4](https://arxiv.org/pdf/2608.16035v1#page=16) asks how many shared vertices are needed in a construction of crown-free hypergraphs. A graph records which pairs of columns must distinguish every pair of rows. We give an exact formula for every graph and row count. For each fixed graph, a simpler formula works for **all sufficiently large row counts**. It uses only neighborhood ratios, one-variable integer minima and one independence number.

## 1. Results

Let $`J`$ be a finite simple graph on $`V`$, and let $`N\ge1`$ be an integer. In [Definition 3.2](https://arxiv.org/pdf/2608.16035v1#page=4) each column is a map $`\psi_i:[N]\to Y_i`$. For each edge $`ij`$, the $`N`$ ordered pairs $`(\psi_i(r),\psi_j(r))`$ must be distinct. Write $`a_i=|Y_i|`$. We allow fixed positive real costs $`w_i`$ per symbol. Take all $`w_i=1`$ for the question as stated. Put $`w(A)=\sum_{i\in A}w_i`$ and let $`P_N`$ be the least total cost $`\sum_i w_i a_i`$ of such an array. The elementary lower bound is

```math
 L_N=\min\left\{\sum_i w_i a_i:
 a_i\in\mathbb Z_{\ge1},\quad a_i a_j\ge N\ \text{for every }ij\in E(J)\right\}.
 \tag{1}
```

**Theorem 1.** For fixed $`J,w`$ we have $`P_N=L_N`$ for all sufficiently large $`N`$. For graphs with bipartite 3-core this holds for every $`N`$. In both cases an optimal array can be chosen equitable, meaning the sizes of the fibers within each column differ by at most one.

The threshold in this theorem is not explicit. Section 2 gives a finite formula for $`P_N`$ valid without a threshold, including a test of whether the product bound is sharp. It is exponential in the number of rows. Even $`N=2`$ contains the ordinary maximum independent set problem.

Here is the formula for (1). Remove the isolates $`Z`$. In the remaining graph, write $`\Gamma(S)`$ for the set of vertices adjacent to some member of $`S`$. If there is an independent set with $`w(S)>w(\Gamma(S))`$, choose one maximizing $`w(S)/w(\Gamma(S))`$. Record

```math
 A=w(S),\qquad B=w(\Gamma(S)),
```

delete $`S\cup\Gamma(S)`$ and repeat on the induced graph. No new isolates appear, as proved below. Write $`R`$ for the final graph and $`\alpha_w(R)`$ for its maximum independent set weight, zero for the empty graph. For a graph in a weight expression we use its vertex set. Define

```math
 t=\lceil\sqrt N\rceil,\quad
 \epsilon_N=\mathbf 1_{\{N\le t(t-1)\}},
 \qquad
 f_N(A,B)=\min_{1\le k\le N,\ k\in\mathbb Z}\bigl(Ak+B\lceil N/k\rceil\bigr).
```

**Theorem 2.** For every $`N`$,

```math
 \boxed{L_N=w(Z)+\sum_{(A,B)} f_N(A,B)+t\,w(R)-\epsilon_N\alpha_w(R).}
 \tag{2}
```

The sum counts all recorded pairs with repetition. In particular, for each fixed weighted graph,

```math
 P_N=w(Z)+C\sqrt N+O_{J,w}(1),\qquad
 C=w(R)+2\sum_{(A,B)}\sqrt{AB}.
 \tag{3}
```

Indeed the continuous minimum for each pair is $`2\sqrt{ABN}`$, and rounding up both $`\sqrt{BN/A}`$ and $`\sqrt{AN/B}`$ costs at most $`A+B`$ extra. The leading coefficient equals the total weight of the nonisolates exactly when every independent set among them has at least its weight in neighbors. Each recorded pair reduces it by $`(\sqrt A-\sqrt B)^2`$. For example a star with $`d\ge1`$ leaves and unit costs has cost $`\min_k(dk+\lceil N/k\rceil)`$ and coefficient $`2\sqrt d`$, whereas a cycle of length $`m`$ has coefficient $`m`$.

## 2. A formula without a size restriction

Form an auxiliary graph $`Q_N(J)`$ with vertices $`(i,S)`$ for $`i\in V`$ and $`S\subseteq[N]`$ of size at least two. Give this vertex weight $`w_i(|S|-1)`$. Join two distinct vertices $`(i,S),(j,T)`$ when

* $`i=j`$ and $`S\cap T\ne\varnothing`$, or
* $`ij\in E(J)`$ and $`|S\cap T|\ge2`$.

Writing $`\alpha`$ for the maximum total weight of an independent set of this graph, the exact answer is

```math
 \boxed{P_N=Nw(V)-\alpha.}
 \tag{4}
```

Start with a distinct symbol for every row in every column. Combining the rows of $`S`$ in column $`i`$ saves exactly the indicated weight. An independent set specifies disjoint nonsingleton fibers in each column, with all other fibers singletons. Its second constraint is precisely the separation requirement. Conversely any array with unused symbols discarded determines such an independent set. Thus (4) uses $`|V|(2^N-N-1)`$ vertices, with no unknown alphabet sizes. For $`N=2`$ the auxiliary graph is $`J`$ itself.

The distinction between (1) and (4) already matters for $`J=K_4`$, $`N=4`$ and unit weights. Here $`L_N=8`$ and $`P_N=10`$. An alphabet of size one forces three of size at least four. With three binary columns, every pair must realize all four possible pairs of symbols. The columns therefore induce the three different partitions into two pairs. Each pair of rows already agrees somewhere, forcing the fourth column to have four symbols. These partitions and the discrete column achieve ten, and with at most two binary columns the cost is also at least ten.

## 3. Computing the product bound

The choice of sets in Section 1 uses the neighborhood ratios of the [Wu–Zhang bottleneck decomposition](https://ijcai.org/proceedings/2016/0034.pdf#page=2). We give the details needed for the integer objective. We use the weighted form of Hall's theorem. Demand on the left of a finite bipartite graph can be sent along edges to capacities on the right if every left subset has demand at most the capacity of its neighbors. This follows by adding a source and sink with these capacities, giving the middle edges capacity greater than the total demand and applying max-flow min-cut.

For one removal put $`Y=\Gamma(S)`$. If $`T`$ is independent in what remains, there is no edge from $`T`$ to $`S`$. The neighbors of $`S\cup T`$ are $`Y`$ together with the residual neighbors $`\Gamma'(T)`$. Maximality gives

```math
 \frac{A+w(T)}{B+w(\Gamma'(T))}\le\frac AB,\qquad
 B w(T)\le A w(\Gamma'(T)).
 \tag{5}
```

This rules out new isolates and shows that successive ratios $`A/B`$ are nonincreasing.

Use unit total flow from $`S`$ to $`Y`$, with demand $`w_i/A`$ at $`i\in S`$ and capacity $`w_j/B`$ at $`j\in Y`$. Maximality of the ratio applied to subsets of $`S`$ gives Hall's condition, and all capacities are filled. On every edge we have $`A a_i+B a_j\ge f_N(A,B)`$ by (1), since labels can be capped at $`N`$. Averaging by this flow proves the bound $`f_N(A,B)`$ on the cost of the removed vertices.

In $`R`$, the vertices $`U`$ with labels below $`t`$ are independent since $`(t-1)^2\lt N`$. Send demand $`w_i`$ from each $`i\in U`$ to capacities $`w_j`$ on its neighbors. Hall's condition holds by the stopping rule. On each edge the label sum is at least $`2t-\epsilon_N`$. Indeed a sum of $`2t-2`$ permits product at most $`(t-1)^2`$, and $`2t-1`$ permits at most $`t(t-1)`$. The unpaired weight has labels at least $`t`$. The cost on $`R`$ is therefore at least

```math
 t\,w(R)-\epsilon_N w(U)\ge t\,w(R)-\epsilon_N\alpha_w(R).
```

This is attained on $`R`$ by giving a maximum-weight independent set label $`t-\epsilon_N`$ and all others $`t`$.

For each recorded pair give $`S`$ the least minimizing label $`k`$ in $`f_N(A,B)`$ and give $`Y`$ label $`l=\lceil N/k\rceil`$. Since $`A>B`$, swapping the two labels shows $`k\le l`$. Thus $`l\ge t`$. The chosen $`k`$ is nondecreasing from one removal to the next. In fact, if $`r>r'`$ and $`k,k'`$ minimize $`r k+\lceil N/k\rceil`$ and its counterpart at $`r'`$, adding their two optimality inequalities gives $`(r-r')(k-k')\le0`$. For equal ratios the tie rule agrees.

All edges from an earlier group to a later one start in the earlier $`Y`$. Its label $`l`$ works with all later low labels by monotonicity, and with all labels at least $`t`$. If $`\epsilon_N=1`$, then $`k\le t-1`$ in every group, since $`k\ge t`$ would be beaten by $`t-1`$ with partner $`t`$. Thus $`l`$ works with the residual label $`t-1`$ too. Edges inside $`Y`$ have both labels at least $`t`$. Giving the isolates label one proves (2). ∎

## 4. Realizing the labels for all row counts on sparse graphs

First suppose $`J`$ is bipartite and any positive labels satisfying (1) are prescribed. Number the rows from $`0`$ through $`N-1`$. On one side partition them into $`a_i`$ consecutive intervals of sizes differing by at most one, allowing empty intervals. On the other side use residues modulo $`a_j`$. Every interval in column $`i`$ has length at most $`\lceil N/a_i\rceil\le a_j`$ when $`ij`$ is an edge. Hence residues are distinct within the interval.

The two-column extension below is the packing case of [Akhtar and Maity, Lemma 1](https://arxiv.org/pdf/1508.07393#page=6). Their pairwise balance gives counts zero or one when the product of the two alphabet sizes is at least the number of rows. We include the argument in this case.

Any equitable array extends across a new vertex with at most two old neighbors. Make a bipartite multigraph with one edge per row, joining the row's symbols in the two neighbor columns. Replace each missing column by a fresh column with all rows distinct. If the new label is $`a`$, then each old neighbor $`i`$ has fibers of size at most $`\lceil N/a_i\rceil\le a`$. Thus the multigraph has maximum degree at most $`a`$ and has a proper edge coloring with $`a`$ colors by König's edge coloring theorem.

Balance the color classes as follows. If two differ in size by at least two, their union consists of alternating paths and even cycles, ignoring isolated vertices. Some path has one more edge of the larger class. Interchange the two colors on it. This preserves properness and strictly decreases the sum of squared class sizes. Once the sizes differ by at most one the colors give the required new column.

The 3-core is obtained by successively deleting vertices of degree at most two until no such vertex remains. When the core is bipartite, start there and restore the vertices in reverse order. This proves the all-orders assertion of Theorem 1, including all 2-degenerate graphs.

## 5. Realizing comparable labels for large row counts

**Lemma.** Fix a graph $`J`$ without isolates and constants $`0\lt c\le C'`$. For all sufficiently large $`N`$, every integer vector satisfying the edge products in (1) and

```math
 c\sqrt N\le a_i\le C'\sqrt N
```

admits an equitable array. In each column the symbols receiving the larger fiber size can be specified in advance, subject to the sum being $`N`$.

For the empty graph there is nothing to prove. Otherwise take disjoint sets $`X_i`$ of sizes $`a_i`$. To each $`x\in X_i`$ assign a target $`d_x`$ equal to $`\lfloor N/a_i\rfloor`$ or $`\lceil N/a_i\rceil`$, summing to $`N`$ on each $`X_i`$. We seek a simple graph $`G`$ on these classes with edges only across the pairs $`X_i,X_j`$ for $`ij\in E(J)`$. For every such pair require

```math
 e_G(X_i,X_j)=N,\qquad |N_G(x)\cap X_j|=d_x\quad(x\in X_i),
 \tag{6}
```

and likewise in the reverse direction. We will decompose $`G`$ into copies of $`J`$ using one vertex from each designated class.

### The decomposition criterion

We use [Glock, Joos, Kim, Kühn and Osthus, Theorem 3.6 and (3.1)](https://ems.press/content/serial-article-files/32568?nt=1#page=9), the graph formulation of [Keevash's partite decomposition theorem](https://arxiv.org/pdf/1802.05900#page=56). We spell out the specialization. Write $`n=\max_i a_i`$, let $`\iota(x)`$ denote the class index of $`x`$, and set

```math
 p_{ij}=N/(a_i a_j)\quad(ij\in E(J)),\qquad p_{ij}=0\quad\text{otherwise}.
```

There is a fixed $`d>0`$ such that $`dn\le a_i\le n`$ and $`d\le p_{ij}\le1`$ on edges. For this $`d`$ and $`J`$, the theorem supplies a fixed integer $`s`$ and a fixed tolerance $`\eta>0`$. For sufficiently large $`n`$ it suffices, in addition to (6), that for every class $`X_i`$ and every set $`T`$ of at most $`s`$ vertices,

```math
 \left|X_i\cap\bigcap_{x\in T}N_G(x)\right|
 =(1\pm\eta)a_i\prod_{x\in T}p_{i,\iota(x)} .
 \tag{7}
```

Here the template is $`J`$ with its vertices assigned bijectively to their own classes. The density matrix is $`(p_{ij})`$. The first divisibility requirement in the cited theorem uses multiplier $`N`$ for every template edge. The second uses the single integer $`d_x`$ at vertex $`x`$, since the degrees of $`x`$ into the adjacent classes must all be equal. These are exactly (6) with the specified support.

### An exact number of edges

Start with independent edges of probabilities $`p_{ij}`$. With positive probability all the following hold simultaneously.

1. Each required pair has exactly $`N`$ edges.
2. Every count on the left of (7) differs from $`a_i\prod_{x\in T}p_{i,\iota(x)}`$ by at most $`n^{2/3}`$, including the one-vertex counts.
3. For every ordered pair $`u,v`$ of distinct vertices on the same side of a required pair, the number of neighbors of $`u`$ on the opposite side that are not neighbors of $`v`$ differs from $`m p(1-p)`$ by at most $`n^{2/3}`$. Here $`m`$ is the opposite side's size and $`p`$ is this pair's density.

Indeed each nonzero count in 2 or 3 is a sum of at most $`n`$ independent indicators, one for each possible neighbor. In 2 a zero factor forces the count to be zero, so the only case needing concentration has $`T\cap X_i=\varnothing`$. By Hoeffding's inequality the probability of either type of failure, summed over the polynomially many choices, is at most $`O_{J,s}(n^{s+2})\exp(-2n^{1/3})`$. For 1 the binomial count on a pair has integer mean $`N`$, which is a mode. Its probability at $`N`$ is at least $`1/(n^2+1)`$, also when $`p=1`$. Pair totals are independent, so the probability of 1 exceeds the failure probability for 2 and 3 once $`n`$ is large.

### Exact degrees without losing (7)

Work on one required pair at a time. We will change only $`o(n)`$ incidences at each vertex, uniformly. Initially every degree in this pair differs from its target by at most $`n^{2/3}+1`$.

If $`p>1-n^{-1/10}`$, replace the whole pair by a simple graph with the target degrees. List the second side cyclically, starting with all vertices assigned the larger degree, and take $`N`$ terms. Divide this list into successive packets of lengths $`d_x`$ for the vertices of the first side. No packet repeats a vertex since $`d_x`$ is at most the size of the other side. The second-side counts are exactly as assigned. Both the initial and new graphs omit only $`O(n^{9/10})`$ possible neighbors at each vertex, proving the change bound.

Otherwise first correct the degrees on one side, then on the other. If $`u`$ has surplus and $`v`$ has deficit on the side being corrected, replace an edge $`uz`$ by $`vz`$ where $`z`$ is not yet adjacent to $`v`$. This preserves all degrees on the opposite side. Since each side's target sum is $`N`$, these moves finish the correction whenever the required $`z`$ can be found.

To see that it can, never choose $`z`$ if it has already served as the middle vertex of at least $`n^{5/6}`$ moves in this pair. Each vertex serves as a surplus or deficit endpoint at most $`n^{2/3}+1`$ times, since its degree moves monotonically to its target in its own phase and is unchanged in the other phase. There are $`O(n^{5/3})`$ moves in total, so $`O(n^{5/6})`$ middle vertices are barred at any time. Up to any step each individual vertex has had at most $`n^{2/3}+1+2\lceil n^{5/6}\rceil`$ incidence changes. Property 3 initially supplied at least

```math
 d^2 n^{9/10}-n^{2/3}
```

choices for each ordered pair $`u,v`$, since $`m\ge dn`$, $`p\ge d`$ and $`1-p\ge n^{-1/10}`$. Changes at $`u,v`$ and barred vertices together exclude only $`O(n^{5/6})`$ choices. This proves availability throughout both phases.

Now (6) holds. Each count in (7) changed by at most the sum of the incidence changes at the vertices of $`T`$, hence by $`o(n)`$. When its target is positive it is at least $`d^{s+1}n`$ (take $`d\le1`$). When zero it remains zero by the support condition. This proves (7).

Each copy in the resulting partite decomposition uses one edge in any fixed required pair, so there are exactly $`N`$ copies. Use the vertices of a copy as one row. Distinct copies cannot give the same pair in adjacent columns, since then they would share an edge. Each symbol $`x`$ occurs $`d_x`$ times, by counting the edges from $`x`$ into any one neighboring class. This proves the lemma. ∎

To finish Theorem 1, assign one symbol to each isolate. With at least one edge, taking all labels equal to $`t`$ gives $`L_N\le t w(V)`$. In any minimizing vector each label is at most $`t w(V)/\min_i w_i`$. A nonisolate has a neighbor, so the edge inequality also bounds its label below by $`N\min_i w_i/(t w(V))`$. These are the fixed comparison constants required by the lemma. ∎

## 6. The second term in the crown construction

Take a fixed template $`G=(P,E)`$ without isolated vertices and a private set $`B`$ as in [Ramani's Theorem 3.3](https://arxiv.org/pdf/2608.16035v1#page=4), with $`b=|B|>0`$ and $`m=|E|>0`$. Its port graph $`J`$ joins two points of $`P\setminus B`$ if they occur together on an edge of $`G`$. Use unit costs. The construction has one private vertex per point of $`B`$ per row and one tagged vertex per used symbol in each port column. Thus the minimum number of vertices for $`N`$ rows in this construction is exactly $`bN+P_N`$. In fact, failing to separate two rows on an edge of $`J`$ would make two copies of a template edge share at least two vertices.

The largest number of edges obtainable this way with at most $`n`$ vertices is

```math
 \frac{m}{b}n-\frac{mC}{b^{3/2}}\sqrt n+O_{G,B}(1).
 \tag{8}
```

Indeed $`P_N`$ is nondecreasing by restriction to fewer rows. If $`N`$ is the last feasible integer, (3) at $`N`$ and $`N+1`$ gives $`n=bN+C\sqrt N+O_{G,B}(1)`$. Thus $`\sqrt N=\sqrt{n/b}+O_{G,B}(1)`$, and substitution gives (8) since each row contributes $`m`$ edges. This is an optimum within the specified construction. It gives a lower bound for the unrestricted Turán problem.

Here are two examples from the [extremal blocks for the truncated-plane question](https://github.com/1337isnot1337/solved-conjectures/blob/5e71a0f015c440cc3086f2cd36ababc123d5982c/results/ramani-crown-blocks/PROOF.md).

* In the pencil construction with $`2\le h\lt q`$, the port graph consists of the isolated center and a complete $`(q+1-h)`$-partite graph with $`q`$ vertices per part. The parts are the unselected lines through the center with that point removed. Pairs from different parts lie together on a retained line avoiding the center. The nonisolates have positive regular degree and independence number $`q`$. Consequently $`P_N=1+q(q+1-h)t-q\epsilon_N`$ for all sufficiently large $`N`$.
* In the order-eight construction a port is the intersection of two of the nine deleted lines. Two ports have a retained joining line exactly when their pairs of deleted lines are disjoint. This graph on $`\binom92=36`$ vertices is regular of positive degree and has independence number eight. Indeed a pairwise intersecting family of two-element sets either has a common point or lies in a triangle. Thus $`P_N=36t-8\epsilon_N`$ for all sufficiently large $`N`$.

In both examples the regular part needs no removals in (2), since counting incident edges gives $`|\Gamma(S)|\ge |S|`$ for every independent set in a positive regular graph.

## 7. When do the products suffice at every order?

Here is a finite test for the graphs whose nonisolates need no removals in (2). It applies, for instance, to every regular graph with unit costs. It also applies to any graph if we weight each nonisolate by its degree, by counting edges from an independent set.

**Theorem 3.** Suppose $`w(I)\le w(\Gamma(I))`$ for every independent set $`I`$ of nonisolates. Then the following are equivalent.

1. $`P_N=L_N`$ for every positive integer $`N`$.
2. $`P_4=L_4`$.
3. $`J`$ is 3-colorable.

Whenever these hold, there is an equitable optimal array at every order.

*Proof.* Discard the isolates and assume there is at least one edge. The first implication is immediate. For $`N=4`$ we have $`L_4=2w(V)`$ on the remaining graph. Equality forces every label to be two. Indeed, in the residual flow of Section 3 a label one would send positive weight to labels at least four, at a strict cost of at least five per matched unit instead of four. With no label one, positivity of the weights forces all labels to equal two. Each column therefore partitions the four rows into two pairs, since it has a neighbor and the four ordered binary pairs must all occur. Adjacent vertices use different partitions. The three partitions give a proper 3-coloring.

Conversely fix a 3-coloring. Use the minimizing residual labels in (2), assigning $`t-1`$ to a maximum-weight independent set only if $`\epsilon_N=1`$, and $`t`$ to everyone else. Make three equitable columns of size $`t`$ that distinguish the rows in every pair. This is possible by Section 4 on a triangle since $`t^2\ge N`$. Give each vertex with label $`t`$ the column for its color. The neighbors of a vertex with label $`t-1`$ all have label $`t`$ and use at most two different columns, since its own color is excluded. The extension argument of Section 4 applies to those column types, using $`t(t-1)\ge N`$. These extensions are independent because the low vertices have no edges between them. This proves the result. ∎

For example, the pencil formula in Section 6 holds for every $`N`$ exactly when $`q+1-h\le3`$. In contrast, the graph in the order-eight example contains a four-clique from four disjoint pairs, so its product formula fails at $`N=4`$.
