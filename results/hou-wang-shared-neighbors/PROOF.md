# Proof for expanded trees with shared neighbors

Use the [notation and constructions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-shared-neighbors/README.md) of the theorem. Put

```math
P=T^{(r)},\qquad t=r-2,\qquad M=k(k-1),\qquad m=M-l.
```

Thus $`H_1`$ has $`m`$ edges and $`H_2`$ has $`M`$. We use the [pair counting lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-shared-neighbors/PAIRS.md) with $`L_0=100(rk+|V(P)|)`$. In particular, rich pairs or triples have enough disjoint extensions to avoid all vertices of a partial copy of $`P`$ and all vertices specified for later use.

## 1. What an embedding would have to use

Neither construction off $`W`$ contains a linear $`k`$-star. A center on $`S`$ needs $`k`$ distinct neighbors in the graph on $`S`$. A center outside it needs a matching of size $`k`$, impossible on $`2k-1`$ vertices or in two cliques of odd order $`k`$.

Suppose $`P`$ embeds, identifying its points with their images. Write $`u=|A\setminus W|`$, $`j=|B\cap W|`$ and let $`p`$ count the private expansion vertices in $`W`$. Then $`u\ge1`$ and $`j+p\le u-1`$. If $`u=1`$, the remaining vertex of $`A`$ gives a forbidden star off $`W`$.

For $`u\ge2`$, there are at least $`ku`$ tree edges incident to $`A\setminus W`$. Acyclicity bounds the number from there to $`B\cap W`$ by $`u+j-1`$. Thus at least

```math
ku-(u+j-1)-p\ge (k-2)u+2
```

expansion edges avoid $`W`$. From the trace of each on $`S`$ choose an edge of the core graph. The chosen pairs form a simple forest. Indeed, the incidence graph of the expansion is a tree obtained by subdividing the original edges and attaching leaves. A repeated pair or a cycle of pairs would give a cycle in it. In $`H_1`$ the forest has at most $`2k-2`$ edges by order. In $`H_2`$ it has at most $`k-1`$ per clique. This forces $`u=2`$, including when $`k=3`$.

Both remaining vertices of $`A`$ must lose an edge to $`W`$ to avoid a linear $`k`$-star off $`W`$. Since $`j+p\le1`$, the only possibility is a shared neighbor $`y\in B\cap W`$, no private vertex in $`W`$, and degree exactly $`k`$ at both vertices. These vertices have no second common neighbor since $`T`$ is a tree. Their remaining edges give two vertex-disjoint linear $`d`$-stars off $`W`$.

Each such star uses at least $`k`$ points of $`S`$, whether centered on $`S`$ or outside. This excludes Family 1. In Family 2 the two stars use all of $`S`$. The other neighbors of $`y`$ in $`T`$ lie in $`W`$. Each of their expansion edges with $`y`$ meets $`W`$ in just that pair and must miss $`S`$ since the two stars have already used it. Consequently $`y`$ needs at least $`b`$ neighbors in $`J`$, a contradiction.

This proves both lower bounds. The forest argument builds on [the even case, Section 6](https://github.com/1337isnot1337/solved-conjectures/blob/0c239ca070466597c70bdc88325c7d30b6c26ea7/research/hou-wang-even-linear-stars/PROOF.md).

## 2. Exceptional vertices and missing pairs

Take an extremal $`P`$-free family $`\mathcal F`$ on $`n`$ vertices. As in [Hou and Wang, Section 3.2](https://arxiv.org/pdf/2610.15447v1#page=22), we use [Füredi and Jiang, Theorem 4.2](https://arxiv.org/pdf/1505.03210#page=6). Here $`P`$ is an $`r`$-tree with at least two private vertices per edge. An outward order of the tree edges exhibits the required tree structure. The smallest crosscut, a set meeting each edge exactly once, has size $`a`$. Indeed $`A`$ is a crosscut, and any nonempty $`I\subseteq A`$ has at least $`(k-1)|I|+1`$ neighbors by counting edges of the forest on $`I\cup N_T(I)`$. Hall's theorem gives a matching saturating $`A`$ and hence $`a`$ disjoint expansion edges. Also $`a\ge2`$. Our lower bound $`D(n)=q\binom n{r-1}+O(n^{r-2})`$ meets the stability hypothesis with constant one, since the exponent saving there is $`1/((r-2)(a+1)+1)\lt 1`$.

Thus there is a $`q`$-set $`W`$ with common link

```math
\mathcal D=\left\{D\in\binom{[n]\setminus W}{r-1}:
D\cup\{w\}\in\mathcal F\ \text{for all }w\in W\right\}
```

missing $`o(N^{r-1})`$ sets. Call a vertex outside $`W`$ good if its link in $`\mathcal D`$ has matching number at least $`L_0`$. Each of the $`z`$ other vertices belongs to only $`O(N^{t-1})`$ members of $`\mathcal D`$, by the bounded cover from a maximal matching. Consequently $`z=o(N)`$. If $`z>0`$, at least a constant times $`zN^t`$ edges meeting $`W`$ exactly once are missing from $`\mathcal F`$. In fact each missing member of $`\mathcal D`$ costs at least one such edge, and was counted at most $`r-1`$ times.

Let $`\mathcal A`$ consist of the edges off $`W`$ with at least two good vertices. It contains no linear $`k`$-star. Otherwise send a member of $`A_0`$ to the center and its neighbors to good vertices in the respective petals other than the center. Send the remaining vertices of $`A`$ to $`W`$ bijectively, and the unplaced vertices of $`B`$ to unused good vertices. For each unbuilt edge, its endpoints are in $`W`$ and at a good vertex, respectively. The link matching at the latter in $`\mathcal D`$ gives fresh private vertices. This embeds $`P`$.

The remaining family $`\mathcal B`$ off $`W`$ has size at most

```math
|V(P)|\left(\binom z{r-1}+N\binom z{r-2}\right).
```

The parenthesis bounds the number of $`(r-1)`$-sets in these edges. In any nonempty subfamily some such set has positive degree at most $`|V(P)|`$. Otherwise embed $`P`$ in outward order. To grow at an old vertex, start with a previously embedded edge containing it. Replace the other $`r-1`$ vertices one at a time, keeping all earlier replacements. Each step can use a fresh point since the retained $`(r-1)`$-set has more than $`|V(P)|`$ extensions. This gives the next edge and eventually the whole expansion. Now repeatedly remove the edges through a set of small positive degree, charging it only once. This proves the bound.

For $`z>0`$ this is $`O(Nz^{r-2})=o(zN^t)`$ since $`r\ge4`$. Meanwhile $`|\mathcal A|\le M\binom Nt+O(N^{t-1})`$ by the counting lemma. Comparing with Family 1 gives $`z=O(1)`$. In particular $`|\mathcal B|=O(N^{t-1})`$. Counting the missing members of $`\mathcal D`$ through the $`z`$ exceptional vertices again, pair overlaps now cost only $`O(N^{t-1})`$, so at least

```math
z\binom Nt-O(N^{t-1})
```

edges meeting $`W`$ exactly once are missing.

Make a graph $`J`$ on $`W`$ by including a pair if its completions with all remaining $`t`$ points outside $`W`$ have matching number at least $`L_0`$. Let $`h`$ be the number of absent pairs. Each costs $`\binom Nt-O(N^{t-1})`$ further edges, disjoint from the preceding losses. We have proved

```math
|\mathcal F|\le D(n)+|\mathcal A|-(z+h)\binom Nt+O(N^{t-1}).
\tag{1}
```

## 3. Using a shared neighbor

Choose $`y\in B_0`$ of degree $`b+2`$ and two of its neighbors in $`A_0`$. Suppose $`\mathcal A`$ contains two vertex-disjoint linear $`d`$-stars with good centers. If some $`w\in W`$ has $`b`$ neighbors in $`J`$, a copy of $`P`$ follows.

Indeed place $`y`$ at $`w`$ and the chosen two vertices of $`A_0`$ at the centers. Place their other neighbors in $`B`$ at good vertices in the respective petals, distinct from the centers. These two sets of neighbors are disjoint. Map the $`b`$ other neighbors of $`y`$ to distinct neighbors of $`w`$ in $`J`$. Fill out the bijection from the rest of $`A`$ to the rest of $`W`$, then assign all remaining $`B`$ vertices to unused good vertices. The two stars realize the required edges off $`W`$. Choose fresh private points for pairs inside $`W`$ by the definition of $`J`$ and for the other edges via $`\mathcal D`$. In particular the two centers being good allows us to join them to $`w`$. This construction works also for $`b=0`$ with any $`w\in W`$.

## 4. The case $`\Delta(J)\ge b`$

By Section 3 no two such stars exist. We show that $`z=0`$. Suppose first $`1\le z\le l`$. In the notation of the counting lemma every graph $`G_v`$ has

```math
e(G_v)\le m+z-1 .
```

Otherwise the graph bound would give two disjoint copies of $`K_k`$ with at most $`l-z`$ edges deleted in total. Each clique retains at least $`k-2(l-z)=2z+1`$ vertices of degree $`d`$. In each we can choose a good one, and the two disjoint graph stars at these centers extend to disjoint linear $`d`$-stars in $`\mathcal A`$. This contradicts Section 3. So (1) and the counting lemma with $`U=m+z-1`$ give an upper bound smaller than Family 1 by at least $`\binom Nt-O(N^{t-1})`$. For $`z>l`$ the same contradiction follows with $`U=M`$.

Thus $`z=0`$. No $`G_v`$ can have more than $`m`$ edges by the same two-clique argument. Applying the lemma with $`U=m`$ and comparing (1) with Family 1 gives $`h=0`$ and $`|\mathcal A|\ge m\binom Nt-O(N^{t-1})`$. The lemma supplies a graph $`H`$ with $`m`$ rich pairs equal to $`G_v`$ except at boundedly many $`v`$. It cannot have two disjoint $`d`$-stars, since they would extend as before. By the graph bound, after isolated vertices are removed $`H`$ is $`d`$-regular on $`2d+1`$ vertices with matching number $`d`$.

## 5. The case $`\Delta(J)\lt b`$

Here $`b\ge1`$ and $`h\ge c`$. Family 2 has size

```math
D(n)+(M-c)\binom Nt+O(N^{t-1}).
```

Applying (1) with the counting lemma for $`U=M`$ forces $`z=0`$, $`h=c`$ and $`|\mathcal A|\ge M\binom Nt-O(N^{t-1})`$. The resulting graph $`H`$ of $`M`$ rich pairs is $`H_2`$ on its support $`S`$ by the graph bound.

We claim every member of $`\mathcal F`$ meeting $`W`$ in an absent pair of $`J`$ must touch $`S`$. Otherwise consider such an edge $`F`$ with pair $`ww'`$. The sum of deficits from degree $`b-1`$ in $`J`$ is at most one, since $`h=c`$. Thus some endpoint, say $`w`$, has degree $`b-1`$. Use $`F`$ to supply the last of the $`b`$ required pairs at $`w`$ in Section 3, placing one of the other neighbors of $`y`$ at $`w'`$. We can first extend a spanning star from each clique of $`H_2`$ to disjoint linear $`d`$-stars avoiding $`F`$, since their pairs are rich and $`F`$ misses $`S`$. Reserve the private points of $`F`$ during all choices and complete the embedding as in Section 3. This is a contradiction. It follows that at least $`c\binom{N-2k}t`$ edges meeting $`W`$ are missing, with no error term.

## 6. Exact counts off $`W`$

In both cases all vertices outside $`W`$ are good and $`\mathcal A`$ is the entire family there. Write $`S`$ for the support of $`H`$. Every edge meeting $`S`$ has a trace with no isolated vertex in $`H`$. Otherwise the $`d`$ rich pairs at that vertex extend to a linear $`k`$-star together with the edge.

Only boundedly many edges can miss $`S`$. Indeed choose a matching of size $`d`$ in $`H`$. For all but boundedly many $`v`$ outside $`S`$ we have $`G_v=H`$ up to isolated vertices. An edge missing $`S`$ through any such $`v`$ would give a linear $`k`$-star by extending the matching as rich triples through $`v`$. Thus each edge missing $`S`$ lies entirely among the exceptional vertices for this graph equality.

If there is even one such edge, take $`v`$ in it. For some matching pair $`e`$ the triple $`e\cup\{v\}`$ is not rich, so is in only $`O(N^{r-4})`$ edges. The family counted by $`f_H(N)`$ contains $`\binom{N-|S|-1}{r-3}`$ edges through this triple with trace exactly $`e`$. This loss exceeds the bounded gain. Thus $`|\mathcal A|\le f_H(N)`$, with equality only for the full family of allowed traces.

In Section 4 we still have to optimize over $`d`$-regular $`H`$ on $`2d+1`$ vertices. The number $`s_3(H)`$ of allowed three-element traces is

```math
s_3(H)=(2d+1)\binom d2-2\,\#\{\text{triangles of }H\}
```

by counting adjacent pairs of edges. By [Chung and Frankl, Theorems 5.1–5.2](https://fanchung.ucsd.edu/mypaps/fanpap/94_nostar.pdf#page=11), in the form [Hou and Wang, Theorem 2.9](https://arxiv.org/pdf/2610.15447v1#page=14), there are at least $`l(l-1)`$ triangles, with equality precisely for $`H_1`$. The number of pairs is fixed. Three-element traces contribute $`s_3(H)\binom{N-2d-1}{t-1}`$, while larger ones contribute $`O(N^{t-2})`$. Thus $`H_1`$ is the unique maximizer up to isomorphism for large $`N`$. This proves the exact upper bounds in both cases. Equality requires every permitted set meeting $`W`$ and the full corresponding family off $`W`$.

## 7. Comparing the two answers

When $`b=0`$ only Section 4 applies. Otherwise the difference between Family 2 and Family 1 has leading term $`(l-c)\binom Nt`$ if $`l\ne c`$. When $`l=c`$, expand both counts in binomial coefficients with top argument $`N-2k`$. The coefficient of $`\binom{N-2k}{t-1}`$ in Family 1 minus Family 2, after canceling $`D(n)`$, is

```math
m+s_3(H_1)-2\binom k3 >0 .
```

Here $`m`$ comes from Pascal's identity. For the sign, $`s_3(H_1)=(2d+1)\binom d2-2l(l-1)`$ exceeds $`2\binom{d+1}3`$ for $`d\ge2`$. This settles the tie and the classification.
