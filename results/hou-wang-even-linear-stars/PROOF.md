# Even linear stars and expanded trees

OpenAI Codex and Cinna Davis

A linear star $`\mathcal L_j^r`$ consists of $`j`$ sets of size $`r`$, any two of which meet in exactly the same single vertex. We call that vertex the center. The expansion $`T^{(r)}`$ of a tree $`T`$ adds $`r-2`$ new vertices to each edge, using disjoint sets of new vertices.

We answer [Hou and Wang, Problem 4.1(a)](https://arxiv.org/pdf/2610.15447v1#page=26). Their four-petal example shows that the three-uniform rule misses some larger traces. The extra choice in the construction below is forced by the triples through one vertex. We first prove that an extremal family must give an extremal triple system. The argument works also in uniformity four.

## 1. Construction and theorem

Fix an even $`k=2m\ge4`$ and put $`d=k-1`$. Use a set $`S`$ of $`2k-1`$ vertices, partitioned into

```math
U=\{u_1,\ldots,u_d\},\quad V=\{v_1,\ldots,v_d\},\quad \{x\}.
```

Start with the complete bipartite graph between $`U`$ and $`V`$. For $`1\le i\le m-1`$, replace $`u_iv_i`$ by $`u_ix`$ and $`xv_i`$. This is Hou and Wang's graph $`G_1`$. Denote it by $`H`$. It has

```math
M=d^2+m-1=k^2-3k/2
```

edges, degree $`d-1`$ at $`x`$ and degree $`d`$ elsewhere. The nonneighbors of $`x`$ other than itself form a complete bipartite graph with sides $`U_0=\{u_m,\ldots,u_d\}`$ and $`V_0=\{v_m,\ldots,v_d\}`$. Fix $`v_*\in V_0`$.

Let $`\mathcal R`$ consist of the following subsets $`Q`$ of $`S`$.

1. $`Q`$ is nonempty and $`H[Q]`$ has no isolated vertices.
2. $`Q=\{x\}\cup P`$, where $`P\subseteq U_0\cup V_0`$ meets both sides and satisfies
   $`v_*\in P`$ or $`U_0\subseteq P`$.

On $`n`$ vertices including $`S`$, take all $`r`$-sets whose trace on $`S`$ belongs to $`\mathcal R`$. Write $`\mathcal C_r(n)`$ for the resulting family and

```math
c_r(n)=\sum_{Q\in\mathcal R}\binom{n-2k+1}{r-|Q|}
```

for its size, with the binomial coefficient zero outside the usual range. For instance, at $`k=4`$ the second rule adds the trace $`\{x,u_2,u_3,v_2\}`$ when $`v_*=v_3`$. In general the new traces that omit $`v_*`$ have size at least $`m+2`$.

**Theorem.** Fix $`r\ge4`$. For all sufficiently large $`n`$,

```math
\mathop{\mathrm{ex}}_r(n,\mathcal L_k^r)
=\mathop{\mathrm{ex}}_r(n,\{\mathcal L_k^r,2\mathcal L_{k-1}^r\})
=c_r(n),
```

where $`2\mathcal L_{k-1}^r`$ denotes two vertex-disjoint copies. In each problem the only extremal family up to isomorphism is $`\mathcal C_r(n)`$.

If a fixed tree $`T`$ has color classes $`A,B`$ with $`a=|A|\le |B|`$ and $`\min_{v\in A}\deg_T(v)=k`$, then for all sufficiently large $`n`$,

```math
\mathop{\mathrm{ex}}_r(n,T^{(r)})
=\binom nr-\binom{n-a+1}r+c_r(n-a+1).
```

The only extremal family up to isomorphism consists of all $`r`$-sets meeting a fixed $`(a-1)`$-set $`W`$, together with $`\mathcal C_r(n-a+1)`$ on its complement. There is no restriction on common neighbors of the vertices of degree $`k`$ in $`A`$.

**Star lower bounds.** Every edge uses at least two vertices of $`S`$. A star of size $`k`$ centered off $`S`$ would use at least $`2k`$ of them. At any center in $`S\setminus\{x\}`$ each edge must use a different neighbor of the center in $`H`$. At $`x`$ there are only $`d-1`$ neighbors. At most one edge of a star there can come from rule 2, since any two of its sets $`P`$ intersect. Indeed two containing $`v_*`$ meet there, and one containing $`U_0`$ meets every other one. This proves star avoidance. A star of size $`k-1`$ uses at least $`k`$ vertices of $`S`$, so two such stars cannot be disjoint.

## 2. Pairs and triples with many extensions

Let $`\mathcal F`$ be a largest $`\mathcal L_k^r`$-free family on $`n`$ vertices. In the star argument all constants depend only on $`r,k`$. Write $`t=r-2\ge2`$. The first rule gives exactly $`M`$ two-element traces. In particular

```math
|\mathcal F|\ge c_r(n)\ge M\binom{n-2k+1}t
=\frac{M n^t}{t!}+O(n^{t-1}).
\tag{1}
```

For a set $`P`$, its link consists of all $`F\setminus P`$ for $`P\subseteq F\in\mathcal F`$. The matching number $`\nu`$ is the maximum number of pairwise disjoint members. For $`D=10kr`$, call a pair **rich** if its link has matching number at least $`D`$, and a triple **rich** if its link has matching number at least $`rD`$.

We use two elementary observations.

* Given at most $`k`$ rich pairs or triples, we can extend them to edges of $`\mathcal F`$ without introducing any new intersections. We can also avoid a prescribed edge outside the specified intersections. At each step avoid the union of all specified vertices, the prescribed edge if present, and all previous extensions. Fewer than $`D`$ vertices are forbidden, so some member of the link matching misses them.
* The union of a maximal matching covers a family. Thus a family of $`j`$-sets with bounded matching number, $`j\ge1`$, has a bounded cover and size $`O(n^{j-1})`$.

Let $`G`$ be the graph of rich pairs. Then $`\Delta(G)\le d`$, since we could extend a larger star. For each vertex $`z`$ form a subgraph $`G_z`$ of $`G`$, keeping just the edges $`uv`$ disjoint from $`\{z\}\cup N_G(z)`$ for which $`\{u,v,z\}`$ is rich. We have

```math
\nu(G_z)\le d-\deg_G(z),\qquad
e(G_z)\le M-d\deg_G(z).
\tag{2}
```

Indeed a matching in $`G_z`$ gives rich triples centered at $`z`$ that can be used along with all rich pairs through $`z`$. For the second inequality add $`\deg_G(z)`$ vertex-disjoint copies of $`K_{1,d}`$ on new vertices to $`G_z`$. The resulting graph has maximum degree and matching number at most $`d`$. The [Abbott–Hanson–Sauer bound, as stated in Hou and Wang, Theorem 2.3](https://arxiv.org/pdf/2610.15447v1#page=8), gives at most $`M`$ edges. We use only the numerical bound.

## 3. Concentrating the pairs

We show that some $`M`$ pairs of $`G`$ occur in $`G_z`$ for every $`z`$ with only boundedly many exceptions. First we prove

```math
|\mathcal F|\le
\frac1t\binom{n-3}{t-1}\sum_z e(G_z)
+\mathbf 1_{\{r=4\}}\binom{e(G)}2+O(n^{t-1}).
\tag{3}
```

For every vertex $`v`$ its link has matching number at most $`d`$. Choose a cover $`C_v`$ of that link of size at most $`(r-1)d`$ excluding $`v`$. In each $`F\in\mathcal F`$, let each $`v\in F`$ point to one vertex of $`C_v\cap F`$. There are boundedly many patterns of arrows on $`r`$ positions. Write $`J`$ for the graph of mutual choices available in the covers, so $`uv\in J`$ if $`v\in C_u`$ and $`u\in C_v`$. This graph has bounded degree.

Every component of an arrow pattern consists of one directed cycle with trees directed into it. Choose the vertices at the positions of indegree zero and one position on each cycle that forms an entire component. All other positions can be reached by following arrows and have boundedly many choices at each step. With $`b`$ chosen positions the pattern thus accounts for $`O(n^b)`$ edges.

We can discard $`O(n^{t-1})`$ edges by ignoring patterns with $`b\le r-3`$. In every remaining pattern at most two positions were left unchosen. Each component with an attached tree costs at least two such positions, namely its cycle. A bare cycle of length $`j`$ costs $`j-1`$. Since $`r\ge4`$, this leaves just the following possibilities.

* A mutual pair $`uv`$ receives direct arrows from all $`t`$ remaining vertices, called leaves.
* For $`r=4`$ there can also be two disjoint mutual pairs.

Consider the first possibility. Specifying a leaf $`z`$ leaves boundedly many possibilities for $`uv`$, since one endpoint lies in $`C_z`$ and the other is its neighbor in $`J`$.

If any leaf $`z`$ gives a triple $`\{u,v,z\}`$ that is not rich, this bounds the count by $`O(n\cdot n^{r-4})`$, using the bounded cover of that triple's link. If a leaf $`z`$ lies in $`N_G(u)\cup N_G(v)`$, first specify a **different** leaf. This gives boundedly many choices for $`uv`$ and then for $`z`$, again costing $`O(n\cdot n^{r-4})`$ edges.

Among the remaining edges suppose $`uv`$ is not rich. Its link has a cover $`P`$ of size at most $`t(D-1)`$. Each leaf must lie in $`P`$, since otherwise $`P`$ would cover the link of its rich triple, which contains $`rD`$ disjoint sets. This costs only $`O(1)`$ edges per pair of $`J`$ and hence $`O(n)`$ edges overall.

Consequently each surviving edge of the first kind contributes $`t`$ incidences $`(z,uv)`$ with $`uv\in G_z`$. Each incidence has at most $`\binom{n-3}{t-1}`$ completions. In the second possibility, if a mutual pair is not rich then its partner pair in $`J`$ must hit a bounded cover of the first pair's link. Bounded degree in $`J`$ gives just $`O(n)`$ such edges. If both pairs are rich there are at most $`\binom{e(G)}2`$ choices. This proves (3), since $`n=O(n^{t-1})`$.

Now set $`g=e(G)`$ and $`L=\sum_z(M-e(G_z))`$. From (1)–(3),

```math
2dg\le L\le O(1)+\mathbf 1_{\{r=4\}}\frac{g(g-1)}{n-3}.
```

Here the leading term $`(Mn/t)\binom{n-3}{t-1}`$ agrees with (1) to within $`O(n^{t-1})`$. Also $`g\le dn/2`$, so for $`n\ge6`$ the last fraction is at most $`dg`$. Hence $`g=O(1)`$ and $`L=O(1)`$.

For each $`e\in G`$ put $`p_e=|\{z:e\in G_z\}|/n`$. The count just proved leaves, apart from $`O(n^{t-1})`$ edges, only a rich pair and $`t`$ leaves each permitting it. Therefore

```math
|\mathcal F|\le \sum_{e\in G}\binom{np_e}t+O(n^{t-1}),
\qquad
\sum_{e\in G} p_e\le M .
```

By (1), $`\sum_e p_e^t\ge M-O(1/n)`$. Since $`p-p^t\ge p(1-p)`$ on $`[0,1]`$, each $`p_e`$ is either $`O(1/n)`$ or $`1-O(1/n)`$. There are boundedly many terms, so exactly $`M`$ are of the latter kind. Write $`G_*`$ for their graph and $`R`$ for its support, the set of all their endpoints. Then $`G_*\subseteq G_z`$ except at a bounded set $`Z`$ of vertices $`z`$. In particular $`\nu(G_*),\Delta(G_*)\le d`$.

## 4. Recovering a three-uniform extremizer

We now need precision one power of $`n`$ beyond (1). First, only $`O(1)`$ edges $`F\in\mathcal F`$ have a trace $`Q=F\cap R`$ of size at most two that is not an edge of $`G_*`$.

To see this, complete such a $`Q`$ to a pair using fresh vertices off $`R`$ if necessary. Adding that pair to $`G_*`$ breaks the degree bound or the matching bound, by Abbott–Hanson–Sauer. In the degree case a vertex of $`Q`$ already has $`d`$ neighbors in $`G_*`$, all outside $`F`$. Extend these $`d`$ rich pairs to obtain a forbidden star with $`F`$. In the matching case $`G_*`$ has $`d`$ disjoint edges missing $`Q`$. If some $`z\in F\setminus R`$ lies outside $`Z`$, these edges belong to $`G_z`$. Their rich triples through $`z`$ again extend to a star with $`F`$. Thus $`F\subseteq R\cup Z`$, proving the assertion.

Put $`s=|R|`$ and let $`\mathcal T`$ be **all** rich triples contained in $`R`$. Triples there that are not rich account for only $`O(n^{r-4})`$ edges by the link cover bound. Edges using at least four points of $`R`$ also cost only $`O(n^{r-4})`$. Hence

```math
|\mathcal F|\le
M\binom{n-s}t+|\mathcal T|\binom{n-s}{t-1}+O(n^{t-2}).
\tag{4}
```

Form a triple system on any sufficiently large $`N`$ vertices containing $`R`$. Include $`\mathcal T`$ and every triple obtained by adjoining a point outside $`R`$ to a pair of $`G_*`$. This system is $`\mathcal L_k^3`$-free. A star with center off $`R`$ would give a matching of size $`k`$ in $`G_*`$. At a center in $`R`$ the $`k`$ traces would be rich pairs and triples meeting precisely at the center. Extending them greedily in $`\mathcal F`$ is impossible.

We use the [Chung–Frankl theorem](https://fanchung.ucsd.edu/mypaps/fanpap/94_nostar.pdf) for triples in the form of [Hou and Wang, Theorem 1.1](https://arxiv.org/pdf/2610.15447v1#page=4). For even $`k\ge4`$ and sufficiently large $`N`$ the unique largest such system up to isomorphism is $`\mathcal C_3(N)`$. Indeed, at size three, rule 2 gives exactly the triples $`\{x,v_*,u\}`$ for $`u\in U_0`$.

Let $`h=2k-1`$ and $`b=|\mathcal R\cap\binom S3|`$. Comparing triple counts gives

```math
|\mathcal T|-Ms\le b-Mh.
\tag{5}
```

The reverse follows from extremality in uniformity $`r`$. In fact for bounded $`j`$ we have

```math
\binom{n-j}t=\binom nt-j\binom n{t-1}+O(n^{t-2}),
\qquad
\binom{n-j}{t-1}=\binom n{t-1}+O(n^{t-2}).
```

Apply these to (4) and to the count for $`\mathcal C_r(n)`$, where the first two terms are $`M\binom{n-h}t+b\binom{n-h}{t-1}`$. A strict inequality in (5) would cost at least $`\binom n{t-1}`$ before errors of order $`n^{t-2}`$, contradicting (1) and $`|\mathcal F|\ge c_r(n)`$.

Thus our triple system attains equality. For large $`N`$ the pairs of $`G_*`$ are recognizable as those in more than $`\max(s,h)`$ triples. Every other pair has at most $`s`$ completions. The same description identifies $`H`$ in $`\mathcal C_3(N)`$. Hence after relabeling we have $`R=S`$, $`G_*=H`$ and $`\mathcal T=\mathcal R\cap\binom S3`$.

## 5. The larger traces

Take any edge $`F`$ meeting $`S`$, with trace $`Q`$. Each vertex of $`Q\setminus\{x\}`$ has a neighbor in $`Q`$, since otherwise its $`d`$ rich incident pairs would extend to a star with $`F`$. Unless $`x`$ is present and isolated, rule 1 holds.

If $`x`$ is isolated, put $`P=Q\setminus\{x\}\subseteq U_0\cup V_0`$. For every $`u\in U_0`$ the triple $`\{x,v_*,u\}`$ is rich. If $`P`$ missed both $`v_*`$ and $`u`$, extend this triple and the $`d-1`$ rich pairs at $`x`$. Together with $`F`$ this gives $`k`$ petals. Thus $`P`$ contains $`v_*`$ or all of $`U_0`$. In particular it is nonempty, and the neighbor requirement on its vertices forces it to meet both sides. This proves rule 2.

Only $`O(1)`$ edges can miss $`S`$ by Section 4. Suppose one such edge exists and fix $`z`$ in it. The graph $`H`$ has a matching of size $`d`$, for instance $`u_i v_{i+1}`$ with indices cyclic modulo $`d`$. For some pair $`e`$ of this matching, $`e\cup\{z\}`$ cannot be rich, as otherwise we could extend the matching through $`z`$ to a star with the chosen edge. That triple is in just $`O(n^{r-4})`$ edges. Yet $`\mathcal C_r(n)`$ contains $`\binom{n-h-1}{r-3}`$ edges through it with trace exactly $`e`$. This loss exceeds any bounded gain. Hence no edge misses $`S`$, and $`\mathcal F=\mathcal C_r(n)`$ by maximal size.

This proves both assertions for stars, since the unique largest family for the single prohibition also obeys the second prohibition.

## 6. Expansions of trees

Write $`N=n-a+1`$. For $`a=1`$ the result follows from the star case, so suppose $`a\ge2`$.

### Lower bound

Use all sets through $`W`$ and the family $`\mathcal C_r(N)`$ off $`W`$. Suppose a copy of the expansion occurs and identify its points with their images. Write $`u=|A\setminus W|\ge1`$, $`j=|B\cap W|`$, and let $`p`$ count the private expansion vertices in $`W`$. Then $`j+p\le u-1`$. If $`u=1`$ all expanded edges at the remaining vertex of $`A`$ avoid $`W`$, giving a forbidden star.

For $`u\ge2`$, at least $`ku`$ edges of the tree are incident to $`A\setminus W`$. At most $`u+j-1`$ of these meet $`B\cap W`$, by acyclicity, and at most $`p`$ further expansions meet $`W`$. Thus at least

```math
ku-(u+j-1)-p\ge(k-2)u+2
```

expanded edges avoid $`W`$. Select two vertices of $`S`$ in each of them. The selected pairs form a simple forest on $`S`$. Indeed the incidence graph of the expansion is obtained by subdividing every tree edge and attaching leaves, so parallel pairs or a cycle of pairs are impossible. Hence there are at most $`2k-2`$ such edges, forcing $`u=2`$.

Each of these two vertices of $`A`$ must lose at least one incident edge to $`W`$ to avoid a $`k`$-star off $`W`$. Since $`j+p\le1`$, this requires one common neighbor in $`B\cap W`$, no private vertex in $`W`$, and degree exactly $`k`$ at both vertices. They have no other common neighbor since $`T`$ is a tree. Their remaining expansions are two disjoint $`(k-1)`$-stars off $`W`$, a contradiction.

### Upper bound

As in [Hou and Wang, Section 3.2](https://arxiv.org/pdf/2610.15447v1#page=23), a star outside a set with a large common link will suffice to embed the expansion. We give the details using just the stability theorem and a count of exceptional vertices.

Write $`P=T^{(r)}`$ and $`\ell=|V(P)|`$. A crosscut meets every edge in exactly one point. The minimum size of a crosscut of $`P`$ is $`a`$. Indeed $`A`$ is a crosscut. For any nonempty $`I\subseteq A`$ the forest on $`I\cup N_T(I)`$ has at least $`k|I|`$ edges, so $`|N_T(I)|\ge(k-1)|I|+1`$. Hall's theorem gives a matching saturating $`A`$, and the corresponding expansions are disjoint.

Let $`\mathcal F`$ be a largest $`P`$-free family. It has size at least $`\binom nr-\binom Nr=(a-1)\binom n{r-1}+O(n^{r-2})`$. We apply [Füredi and Jiang, Theorem 4.2](https://arxiv.org/pdf/1505.03210#page=6). The expansion is a 2-reducible $`r`$-tree. Order the tree edges outwards from a root, so each expanded edge after the first meets the preceding union in just one point, and every edge has at least $`r-2\ge2`$ private points. The size hypothesis holds with $`K=1`$ since $`\beta=1/((r-2)(a+1)+1)\lt1`$. Thus there is a set $`W`$ of size $`a-1`$ whose common link

```math
\mathcal D=\left\{D\in\binom{[n]\setminus W}{r-1}:
D\cup\{w\}\in\mathcal F\text{ for every }w\in W\right\}
```

misses only $`o(n^{r-1})`$ sets on the complement of $`W`$.

Call a vertex outside $`W`$ good if its link in $`\mathcal D`$ has a matching of size at least $`\ell`$. Write $`z`$ for the number of other vertices outside $`W`$. Each of those has degree $`O(n^{r-3})`$ in $`\mathcal D`$ by the cover observation. It lies in $`\Omega(n^{r-2})`$ missing sets. Each missing set is counted at most $`r-1`$ times, so $`z=o(n)`$. Also, whenever $`z>0`$, the number of missing edges of $`\mathcal F`$ meeting $`W`$ is at least $`c z n^{r-2}`$ for some constant $`c>0`$, since every missing set fails at some $`w\in W`$.

The subfamily off $`W`$ with at least two good vertices per edge is $`\mathcal L_k^r`$-free. Otherwise send a degree-$`k`$ vertex of $`A`$ to the center of such a star, its neighbors to distinct good vertices in the respective petals off the center, and the private points of those edges to the remaining petal vertices. Send the other vertices of $`A`$ bijectively to $`W`$, and the unassigned vertices of $`B`$ to unused good vertices. There are $`N-o(n)`$ good vertices. For every remaining tree edge, its image has one vertex in $`W`$ and a good vertex outside. At the latter take an unused $`(r-2)`$-set from its link matching in $`\mathcal D`$, avoiding all points used so far. Fewer than $`\ell`$ points are occupied before each choice. This gives the forbidden expansion.

It remains to bound the family $`\mathcal B`$ of edges off $`W`$ with at most one good vertex. Its shadow, consisting of all $`(r-1)`$-sets in those edges, has size

```math
|\partial\mathcal B|\le\binom z{r-1}+N\binom z{r-2}.
```

We have $`|\mathcal B|\le \ell|\partial\mathcal B|`$. Indeed in any nonempty subfamily some shadow member has degree at most $`\ell`$. Otherwise, starting with any edge, we could embed $`P`$ in the outward order used above. To attach a new edge at an already embedded vertex, start from an earlier edge containing it. Replace each of the other $`r-1`$ vertices in turn, retaining the shared vertex and all replacements made so far. Each time the retained $`r-1`$ points have more than $`\ell`$ extensions, so we can choose a fresh one avoiding all assigned points. This embeds the new edge and proves the claim by contradiction. Repeatedly delete all edges through such a low-degree shadow member, charging at most $`\ell`$ edges to each.

For $`z>0`$ this gives $`|\mathcal B|=O(nz^{r-2})=o(zn^{r-2})`$ since $`r\ge4`$ and $`z=o(n)`$. Then the missing edges meeting $`W`$ outnumber $`\mathcal B`$, while the star-free remainder has at most $`c_r(N)`$ edges. This contradicts the lower bound. Hence $`z=0`$, and equality requires all edges meeting $`W`$ and the unique star extremizer off $`W`$. This proves the theorem.
