# Tihany edges in claw-free graphs

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`G`$ be a finite simple graph with chromatic number $`k`$ and clique number $`\omega`$. An edge $`xy`$ is **Tihany** if
```math
\chi(G-\{x,y\})\ge k-1.
```
Here we delete both vertices. A Tihany edge exists exactly when $`G`$ admits a partition into induced subgraphs of chromatic numbers at least $`2`$ and $`k-1`$. One can take the edge as the first part. Conversely, any edge of the first part leaves the second part intact. We say two vertices *see* each other if they are adjacent.

**Theorem.** Every claw-free graph with $`k>\omega`$ has a Tihany edge.

**Proof strategy.** We prove the implication from the edge case for fuzzy antiprismatic graphs to the edge case for all claw-free graphs. The hypothesis follows by taking $`(s,t)=(2,k-1)`$ in *Prescribed Tihany splits in antiprismatic thickenings*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/THICKENINGS.md>. Here $`k\ge3`$ by the strict gap. We use this input on a whole connected component, with all its multiplicities and partial joins. Section 2 checks the definitions.

When three cliques cover the graph, we fix the resulting partition and choose a compatible presentation with as few labels as possible. Starting from two stable triples that share two labels, we find a single term of a worn hex-chain and determine all its contacts with the remaining vertices. *Three rows with exterior cliques*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/THREE-ROWS.md>, gives an edge in that term by studying colourings of the entire graph.

**Consequences.** For each $`2\le r\le\omega`$ there is a clique $`L`$ of order $`r`$ with $`\chi(G-L)\ge k-r+1`$. For each $`2\le s\le t`$ with $`s+t=k+1`$ there is a partition $`V(G)=S\mathbin{\dot\cup}T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$, even when $`s>\omega`$. The deductions are in *From an edge to every available clique size*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/SIZES.md>. The last case uses Chudnovsky and Seymour, *Claw-free graphs VI. Colouring*, Theorem 1.1, <https://web.math.princeton.edu/~pds/papers/claws6/paper.pdf#page=3>.

László Lovász proposed the partition question for general graphs. See Erdős, *Problems*, problem 2, p. 361, <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>, and <https://www.erdosproblems.com/628>. We use the weak inequalities in Conjecture 1 of Chudnovsky, Fradkin and Plumettaz (CFP), <https://arxiv.org/pdf/1309.1020#page=1>. For claw-free graphs with $`\chi>\omega`$, CFP give a Tihany clique of order at most five in Theorem 1.1 and state an edge-or-triangle conclusion under a three-clique cover in 8.8, <https://arxiv.org/pdf/1309.1020#page=2> and <https://arxiv.org/pdf/1309.1020#page=20>. Neither conclusion is needed below. For $`K_\ell`$-critical claw-free graphs with $`\chi\le5\ell-4`$ see Longbrake and Tariq, Definition 1.8 and Theorem 1.11, <https://arxiv.org/pdf/2406.15164#page=3> and <https://arxiv.org/pdf/2406.15164#page=4>.

Our strip argument follows CFP §9 and Qian Peng and Peiwei Wu, *Prescribed Erdős–Lovász Tihany Splits in Claw-Free, Locally Bipartite, and Small-Stability Graphs*, <https://doi.org/10.5281/zenodo.25025160>, Theorem 2, <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L74-L100>. Their question about a Tihany clique in a worn hex-chain appears at <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L454-L457>. The proof selects its own edge.

Two earlier papers announce general double-critical results that would imply the edge theorem. Our proof is independent of those announcements. We make no priority claim. See the sources and qualifications at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/CLAW-REVIEW.md>.

## 1. A connected obstruction

Take a component of chromatic number $`k`$. Its clique number is less than $`k`$, and a Tihany edge there works in the original graph. From now on $`G`$ denotes this component. Suppose it has no Tihany edge. Every edge $`xy`$ satisfies $`\chi(G-\{x,y\})=k-2`$, since the ends can be restored in two fresh colours. Each vertex has a neighbour. Restoring just that neighbour gives $`\chi(G-x)=k-1`$ for every $`x`$. Thus every proper induced subgraph is $`(k-1)`$-colourable. In particular there is no clique cutset. Otherwise colour each component of its deletion together with the cutset, permuting the $`k-1`$ colours to agree on the cutset. This colours $`G`$ with $`k-1`$ colours.

**Common neighbours.** In any $`(k-2)`$-colouring after deleting the ends of an edge, each colour must occur on a common neighbour. Otherwise give the ends two new colours and move every vertex of the deficient class to the colour of an end it misses. The class is stable, so this uses just $`k-1`$ colours. In particular the common neighbours cannot form a clique, since together with the ends they would contain a $`k`$-clique. We call an edge whose common neighbours form a clique *dense*, allowing the empty clique. This is Stiebitz's colour-class observation and its dense-clique consequence in CFP 3.1–3.2, <https://arxiv.org/pdf/1309.1020#page=5>. See also the attribution before Lemma 2.5 in Balogh, Kostochka, Prince and Stiebitz (BKPS), <https://citeseerx.ist.psu.edu/document?doi=2fe18c26e1e2f128a22a843d148b1381e78b4d9f&repid=rep1&type=pdf#page=4>.

Call a stable triple a *triad*. A graph is *claw-free* if no vertex has three pairwise nonadjacent neighbours. It is *quasi-line* if each open neighbourhood is covered by two cliques. By BKPS, Theorems 1.2 and 1.3, $`G`$ is not quasi-line and contains a triad. Indeed use $`s=2,t=k-1`$ in Theorem 1.2. If there is no triad, $`\alpha(G)=2`$ since $`G`$ is noncomplete, and $`k>\max\{\omega,2\}`$ gives a split by Theorem 1.3. See <https://doi.org/10.1016/j.disc.2008.11.016>, manuscript pp. 1–2 at <https://citeseerx.ist.psu.edu/document?doi=2fe18c26e1e2f128a22a843d148b1381e78b4d9f&repid=rep1&type=pdf#page=2> and <https://citeseerx.ist.psu.edu/document?doi=2fe18c26e1e2f128a22a843d148b1381e78b4d9f&repid=rep1&type=pdf#page=3>.

## 2. Labels, resolutions and the antiprismatic input

We use Chudnovsky and Seymour (CS), *Claw-free graphs V. Global structure*, <https://doi.org/10.1016/j.jctb.2008.03.002>. Page links throughout refer to the linked PDFs. See <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=3> and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=4> for the conventions.

Distinct labels in a trigraph are strongly adjacent, strongly antiadjacent or semiadjacent. A semiadjacent pair counts as both adjacent and antiadjacent. These pairs, called semiedges, form a matching. A strong clique has all pairs strongly adjacent. A triad has all pairs antiadjacent. A claw consists of a centre adjacent to the three members of a triad. Claw-free means having no such induced configuration.

In a thickening, the labels are replaced by disjoint nonempty strong cliques, called fibres, partitioning the vertex set. Strong adjacency and strong antiadjacency prescribe the corresponding uniform strong relations between fibres. A semiedge gives a join that is neither strongly complete nor strongly anticomplete. In an ordinary graph this means that both an edge and a nonedge occur. In a trigraph thickening it also allows two singleton fibres with a semiedge between them.

A *resolution* makes each semiedge an edge or a nonedge. In an ordinary thickening every resolution occurs on simultaneous representatives of the fibres. Choose the two representatives together for each semiedge, then choose the rest arbitrarily. A trigraph claw would survive in some resolution, since its required adjacencies and antiadjacencies concern distinct pairs. Hence the base of any such presentation of $`G`$ is claw-free. This argument does not put every copy of a label on a triad through that label.

A trigraph in $`\mathcal S_7`$ is claw-free and has at least two strong edges on each four labels (CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=7>). We check that every ordinary thickening of such a trigraph falls under the input. Take the graph $`H`$ of its strong edges and let $`F`$ be the semiedge matching. Adding any subset of $`F`$ preserves the two four-vertex conditions, so every resulting graph is antiprismatic. Equivalently, each vertex off a triad has exactly two neighbours in it. Three neighbours give a claw, and at most one gives a four-set with at most one edge. Conversely any four-set with at most one edge contains such a triad and fourth vertex.

If an end of a pair in $`F`$ lies in a triad of $`H`$, its mate must be in the same triad. Otherwise adding that pair leaves the triad intact and changes the number of contacts of the mate. Two distinct triads cannot share that pair since their union would have at most one edge. Thus a marked pair avoids all triads at both ends or lies in the unique triad through either end. This verifies the extra pair condition as well as the all-subsets condition of CFP, §2, class $`\mathcal T_3`$, <https://arxiv.org/pdf/1309.1020#page=3> and <https://arxiv.org/pdf/1309.1020#page=4>.

In the complement convention of *Prescribed Tihany splits in antiprismatic thickenings*, the graph on copies is $`\overline G`$, and the maximal resolution on labels is $`\overline H`$. Each resolution is prismatic, meaning that a vertex outside a triangle has exactly one neighbour on it. The input therefore applies, excluding an $`\mathcal S_7`$ presentation of $`G`$.

## 3. The near-antiprismatic convention in the structure theorems

Two parts of the proof use $`\mathcal S_6`$, once for a stripe and once for a three-cliqued term. We specify the convention since the sources differ. In CS V see the definition on <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=7>, the description of $`\mathcal{TC}_3`$ on <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=8> and the $`\mathcal S_6`$ case in the proof of 6.3 on <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=15>.

Begin with three strong rows $`a_0,\ldots,a_n`$, $`b_0,\ldots,b_n`$, $`c_1,\ldots,c_n`$ for $`n\ge2`$. Delete any subset of positive-index labels leaving at least two $`c`$ labels. Thus both zeros remain. Use the following relations among survivors.

* The zeros are strongly antiadjacent or semiadjacent to one another. Each is strongly antiadjacent to every positive label outside its own row.
* For positive indices $`a_i,b_j`$ are adjacent exactly when $`i=j`$. The label $`c_i`$ is strongly adjacent to both $`a_j,b_j`$ when $`j\ne i`$ and antiadjacent to $`a_i,b_i`$.
* The only possible positive semiedges are $`a_ic_i`$, $`b_ic_i`$, $`a_ib_i`$. Each type occurs for at most one index and requires the third label at that index to be deleted. These exceptions are allowed wherever listed, subject to the matching condition.

In *Claw-free graphs VII. Quasi-line graphs* CS explicitly correct the definition in IV and V, <https://web.math.princeton.edu/~pds/papers/claws7/paper.pdf#page=21> and references [3,4] on <https://web.math.princeton.edu/~pds/papers/claws7/paper.pdf#page=36>. We use their antiadjacency rule at positive indices. In particular it allows the listed semiedges incident with $`c_i`$. The description of $`\mathcal{TC}_3`$ in V uses $`H`$ ambiguously after deletion and drops a qualifier in its final sentence. VII, <https://web.math.princeton.edu/~pds/papers/claws7/paper.pdf#page=31>, explicitly uses the surviving rows and restricts the class to these near-antiprismatic trigraphs with every label in a triad. Its Theorem 8.4, <https://web.math.princeton.edu/~pds/papers/claws7/paper.pdf#page=33>, restates V, Theorem 4.1 for all three-cliqued claw-free trigraphs, without a quasi-line hypothesis.

The restrictions when all three labels at a positive index survive can also be seen directly under the zero convention above. If $`a_ic_i`$ were semi, then $`a_i`$ would centre a claw on $`a_0,b_i,c_i`$. Similarly for $`b_ic_i`$. If $`a_ib_i`$ were semi, a surviving $`c_j`$ with $`j\ne i`$ would centre a claw on $`a_i,b_i,c_i`$.

At $`j=0`$ the printed rules differ. Applying VII's antiadjacency equivalence also at zero makes both zeros strongly complete to the $`c`$ row. Then neither zero belongs to a triad, which excludes $`\mathcal{TC}_3`$ with the zeros present. Also every surviving $`c`$ sees both markers, which excludes the two-marker stripe $`\mathcal Z_2`$. The convention above for zero follows V. See also Chudnovsky, Ries and Zwols for $`\mathcal{TC}_3`$ at <https://www.columbia.edu/~mc2775/clawsstable1.pdf#page=13> and <https://www.columbia.edu/~mc2775/clawsstable1.pdf#page=14>, and for $`\mathcal Z_2`$ at <https://web.math.princeton.edu/~mchudnov/clawsstable2.pdf#page=9>. In §4 we need only the marked rows. In §6 we recover the zero convention directly from the way the term is chosen.

## 4. Reduction to three cliques

Suppose first that $`V(G)`$ is not the union of three cliques. Apply CS V, Theorem 7.2, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=20>, to the connected graph $`G`$ viewed as a trigraph without semiedges. It is a thickening of a member of $`\mathcal S_1,\mathcal S_3,\mathcal S_7`$, or has the nontrivial strip-structure specified there. Section 2 excludes $`\mathcal S_7`$.

### Circular intervals and the icosahedron

In $`\mathcal S_3`$ labels are points of a circle. Two labels are adjacent if some defining closed arc contains both, and strongly so if one is interior to such an arc (CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=6>). Fix the label of a vertex. In each direction from its point take the longest segment starting there inside an arc containing it, omitting the starting point. An empty direction causes no problem. All labels in each segment form a strong clique, since at most its far end can be an endpoint of the witnessing arc. These segments cover every neighbouring label. Restrict their fibres to actual neighbours and include the other copies of the fixed label in both cliques. This proves the quasi-line property.

For $`\mathcal S_1`$ use CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=5>. The ring $`1,\ldots,10`$ has edges at cyclic distances one and two. The poles $`0,11`$ see the odd and even labels respectively. If $`11`$ is deleted, take any edge between fibres $`4,6`$. The only other common label is $`5`$, strongly joined to both. This remains true when $`10`$ is also deleted and either or both of $`1,4`$ and $`6,9`$ are made semiadjacent. Thus the edge is dense.

On the full icosahedron all joins are fixed. Each label has five neighbours inducing a 5-cycle, directly from the ring description. A stable set has size at most three. Without poles its successive ring gaps are at least three, with one pole the available parity induces a 5-cycle, and with both poles no ring label is available. Hence the same bound holds in the thickening. Writing $`N=|V(G)|`$, vertex criticality gives $`N-1\le3(k-1)`$.

Choose one representative per label. Over the 30 edges on these representatives, sum the sizes of the sets consisting of the two ends and all their common neighbours in $`G`$. Each copy is counted for the five edges incident with its label and for the five edges of that label's neighbourhood. The mean is $`N/3<k`$, whereas §1 requires each size to be at least $`k`$. This handles the icosahedral case directly. Compare CFP, Lemma 4.1, <https://arxiv.org/pdf/1309.1020#page=7>.

### The ends of a strip

See CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=16> for stripes and their thickenings, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=17> and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=18> for the list, and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=19> for (SD1)–(SD4) and the construction of a strip. Compare the proof of CFP 9.3, <https://arxiv.org/pdf/1309.1020#page=21> and <https://arxiv.org/pdf/1309.1020#page=22>.

Fix an edge $`F`$ of the decomposition hypergraph. Write $`R=\eta(F)`$ and $`W=V(G)\setminus R`$. The parts $`\eta(F)`$ partition the vertices into nonempty sets and there are at least two parts, so $`R,W`$ are nonempty. For each end $`h`$ of $`F`$ put
```math
 A_h=\eta(F,h),\qquad
 D_h=\bigcup_{F'\ne F,\ h\in F'}\eta(F',h).
```
By (SD2)–(SD3), $`A_h\cup D_h`$ is a clique and the edges between $`R,W`$ are exactly the union of the joins $`A_h\times D_h`$. The strip is $`G[R]`$ with one new marker for each $`h`$, having neighbourhood $`A_h`$. Theorem 7.2 gives one or two markers. Either there are two markers and just one internal vertex, or the strip is a thickening of a stripe from $`\mathcal Z_0`$, a sublist of $`\mathcal Z_1,\ldots,\mathcal Z_{15}`$. In a stripe the markers are strongly stable and no vertex is adjacent to two markers. Each marker is simplicial, meaning that its closed neighbourhood is a strong clique. Thus no marker is incident with a semiedge. Each keeps a singleton fibre in a stripe thickening.

Ignore joins with an empty side. With none, $`G`$ is disconnected. With just one, say $`A\times D`$, removing $`A`$ separates $`R\setminus A`$ from $`W`$ if $`R\ne A`$, and removing $`D`$ separates $`W\setminus D`$ from $`R`$ if $`W\ne D`$. Otherwise $`G`$ is complete. Hence every strip has two effective ends. If every part has one internal vertex, the two end cliques at each such vertex cover its neighbourhood. This again gives a quasi-line graph.

Choose a part with more than one internal vertex. Its strip is a thickened stripe, necessarily from $`\mathcal Z_1,\ldots,\mathcal Z_5`$ with both markers present. Write its joins as $`A\times D`$ and $`B\times E`$, with $`A,B\subseteq R`$. We know $`A\cap B=\varnothing`$ by the stripe condition. The outside sets $`D,E`$ may overlap. If $`d\in D\setminus E`$ and $`a\in A`$, all neighbours of $`d`$ in $`R`$ belong to $`A`$, and all neighbours of $`a`$ in $`W`$ belong to $`D`$. Thus every common neighbour belongs to the clique $`A\cup D`$, making $`ad`$ dense. It follows that $`D\subseteq E`$ and by symmetry $`D=E`$. This clique separates $`R`$ from any remaining outside vertex. We have proved
```math
 D=E=W,\qquad N_G(w)\cap R=A\cup B\quad(w\in W).
```

### The five two-marker possibilities

**$`\mathcal Z_1`$.** The labels have a linear order with the markers at the extremes. Between any adjacent pair, every intermediate label is strongly adjacent to both. For an internal vertex its neighbours at earlier labels form a clique, and likewise for later labels. Include its other fibre members on both sides. If its label sees the left marker, all earlier internal labels see that marker too, so $`W`$ can be included on the earlier side. The right marker works in reverse, and no label sees both. For $`w\in W`$ use $`(W\setminus\{w\})\cup A`$ and $`(W\setminus\{w\})\cup B`$. This is quasi-line.

**$`\mathcal Z_2,\mathcal Z_4`$.** Both have three strong rows with markers $`a_0,b_0`$ in the first two. In $`\mathcal Z_2`$ these are the strongly antiadjacent zeros of §3. In $`\mathcal Z_4`$ the third row is $`\{c_1,c_2\}`$. In either case every vertex in the rest of the first row sees the first marker and hence belongs to $`A`$. Place $`W`$ with that row. This gives a cover by three cliques whatever the contacts between rows.

**$`\mathcal Z_3`$.** The underlying simple graph has a path $`h_1h_2h_3h_4h_5`$ with the two ends of degree one. Every edge meets $`h_2,h_3`$ or $`h_4`$. The labels are edges, with the line trigraph rule from CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=5>. Incident edges are adjacent, strongly so at an end of degree at least three, and disjoint edges are strongly antiadjacent. Only the relation between $`h_2h_3`$ and $`h_3h_4`$ is modified. The markers are $`h_1h_2,h_4h_5`$. Thus $`A,B`$ are the remaining stars at $`h_2,h_4`$ respectively. Even at a star of degree two, simpliciality forces the marker's adjacency to be strong. An edge $`h_2h_4`$ would see both markers, so is absent. The modification is across the terminals. All residual labels are incident with $`h_3`$. If there are at least two, its degree is at least four counting the two path edges, so these labels form a strong clique. Again $`W\cup A`$, $`B`$ and the residual fibres give three cliques, allowing an empty remainder.

**$`\mathcal Z_5`$.** Use the numbering of $`\mathcal S_2`$ on <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=6>. Both markers $`7,8`$ survive and $`13`$ is absent since it would see both. Then the internal neighbours of the markers are the fibres at $`1,2`$ and $`4,5`$ respectively. Delete the markers and use a new label $`z`$ with fibre $`W`$. It is strongly adjacent precisely to $`1,2,4,5`$. The only further possible deletions are $`11,12`$. The only possible semiedge is $`9,10`$.

Here are the nonneighbours on the largest remaining support, first taking $`9,10`$ adjacent. For the other resolution add each to the other's list.

| Label | Nonneighbours |
|---|---|
| 1 | 3, 4, 5, 10, 12 |
| 2 | 4, 5, 6, 10, 11 |
| 3 | 1, 5, 6, $`z`$ |
| 4 | 1, 2, 6, 9, 12 |
| 5 | 1, 2, 3, 9, 11 |
| 6 | 2, 3, 4, $`z`$ |
| 9 | 4, 5, $`z`$ |
| 10 | 1, 2, $`z`$ |
| 11 | 2, 5, 12, $`z`$ |
| 12 | 1, 4, 11, $`z`$ |
| $`z`$ | 3, 6, 9, 10, 11, 12 |

Among $`1,\ldots,6`$ the only triads are the two alternating triples of a 6-cycle. For a triad through $`z`$ the other two labels must be a nonadjacent pair in its list. In the graph with $`z`$ removed the nonneighbours of $`9`$ form a clique in either resolution, as do those of $`10`$. In that graph $`11`$ can occur in a triad only with $`2,5`$, and $`12`$ only with $`1,4`$.

For each resulting triad the last three columns below give the labels missed by its respective members, excluding the triad itself. The last row occurs only when $`9,10`$ are nonadjacent.

| Triad in order | First | Second | Third |
|---|---|---|---|
| $`1,3,5`$ | $`4,10,12`$ | $`6,z`$ | $`2,9,11`$ |
| $`2,4,6`$ | $`5,10,11`$ | $`1,9,12`$ | $`3,z`$ |
| $`11,2,5`$ | $`12,z`$ | $`4,6,10`$ | $`1,3,9`$ |
| $`12,1,4`$ | $`11,z`$ | $`3,5,10`$ | $`2,6,9`$ |
| $`z,3,6`$ | $`9,10,11,12`$ | $`1,5`$ | $`2,4`$ |
| $`z,11,12`$ | $`3,6,9,10`$ | $`2,5`$ | $`1,4`$ |
| $`z,9,10`$ | $`3,6,11,12`$ | $`4,5`$ | $`1,2`$ |

Each row partitions the eight other labels. Thus every outside label sees exactly two of the three. This property persists on deleting $`11`$ or $`12`$ or both. Both resolutions are antiprismatic. For a mixed join use the nonedge resolution as $`H`$ in §2, so $`\{z,9,10\}`$ is the only triad through either marked label. This gives the excluded fuzzy antiprismatic presentation of $`G`$.

This exhausts Theorem 7.2. Hence $`V(G)`$ is covered by three cliques.

## 5. Closing two triads

Make the cover a partition by assigning each vertex to one covering clique. The triad in $`G`$ requires all three rows. Among presentations of this same graph as an ordinary thickening of a trigraph $`T`$ with three strong rows inducing this partition, choose one with fewest labels. Singleton fibres give a candidate. By §2, $`T`$ is claw-free. We minimize only the number of labels, with no colouring assumption on $`T`$.

Two mergers are therefore impossible.

1. A set of two or more labels in one row cannot have every other label strongly complete or strongly anticomplete to it.
2. Take nonempty sets in two distinct rows with at least one set nonsingleton. It is impossible that every other label is strongly complete or strongly anticomplete to each of the two sets separately.

Indeed merge the fibres of each specified set into one clique. In the second case prescribe the mutual relation of the two new labels by whether the actual join is full, empty or mixed. All other relations to them are uniform and strong, so any new semiedge still meets no other. The resulting presentation respects the partition and has fewer labels.

Since $`T`$ cannot be antiprismatic, four labels have at most one strong edge. Their row counts must be $`2,1,1`$, and every cross pair is antiadjacent. This gives two triads with two common labels. Starting with their union, repeatedly adjoin any label making a triad with two already present. Let $`U`$ be the final set. Every label of $`U`$ lies in a triad of $`T[U]`$.

We use the closure argument from the proof of CS IV, *Decomposition theorem*, 16.1, <https://web.math.princeton.edu/~mchudnov/claws4.pdf#page=76> and <https://web.math.princeton.edu/~mchudnov/claws4.pdf#page=77>. We give the argument since the statement there has a proper-subset hypothesis and here $`U`$ can be all of $`V(T)`$.

An outside label has at least two strong neighbours in every triad in $`U`$, since two antiadjacencies would allow it to be added. It cannot be adjacent to the third member even by a semiedge, by claw-freeness. Thus it strongly misses one row on the initial triad. The fourth label and each later label complete a triad with two earlier labels from distinct rows. Those two contacts determine the third, so the outside label is strongly anticomplete to one whole row in $`U`$ and strongly complete to the other two.

The outside labels missing a given row, say $`C`$, form a strong clique. Suppose two were antiadjacent. Any adjacency between $`C`$ and one of the other rows in $`U`$ gives a claw centred in the other row, with the $`C`$ endpoint and these two outside labels as leaves. If no such adjacency exists, the row $`C`$ in $`U`$ admits the first merger whenever nonsingleton, and the other two rows together admit the second whenever one is nonsingleton. Since $`|U|\ge4`$, this too is impossible.

## 6. One term and its exterior

Apply CS V, Theorem 4.1, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=9>, to the **trigraph** $`T[U]`$ with its three inherited rows. The definitions are on <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=7> and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=8>. The theorem requires neither connectivity nor any minimality assumption. It gives a worn hex-chain of nonempty terms, each a row-respecting thickening of a permutation of one of five templates.

In the chain order, from an earlier to a later term the only row pairs that need not be strongly complete are $`(A,B),(B,C),(C,A)`$. In particular a vertex can have antineighbours in just one row among all later terms, and likewise in just one row among all earlier terms. If a triad meets more than one term, either its earliest or its latest term contains just one of its vertices. The other two would then lie in one strong row. Hence each triad is internal to one term. The initial two triads lie in the same term, and so by induction does each adjoined label. The chain has just one term.

If a template label expanded to two or more labels of $`T[U]`$, its expansion would lie in one row. With no semiedge at the template label it would admit merger 1. With a semiedge, take also the expansion of its unique partner, necessarily in a different row, giving merger 2. In both cases the uniform outside contacts proved in §5 extend the merger to $`T`$. Thus all expansions at this stage are singletons, which preserve even semiadjacency by §2. Up to a permutation, $`T[U]`$ is itself the template. The starting four labels exclude the antiprismatic template $`\mathcal{TC}_4`$.

**The zeros in $`\mathcal{TC}_3`$.** Temporarily allow deletion of either or both zeros, and allow arbitrary strong contacts from any surviving zero to the $`c`$ row. Retain the positive-index rules of §3 and the strong nonedges from each zero to the opposite positive row. Any triad containing $`c_i`$ has one of the forms
```math
 \{a_0,b_0,c_i\},\qquad \{a_i,b_0,c_i\},\qquad \{a_0,b_i,c_i\}.
```
Indeed the only possible positive labels are at index $`i`$, and if all three survive then $`a_i,b_i`$ are strongly adjacent. Among triads of the last two forms, any two distinct triads share at most one label. Hence the original two triads include one of the first form. Thus both zeros survive, and each $`c`$ in the first four labels occurs with both zeros. A later $`c_i`$ also enters with both zeros, since a positive $`a_i`$ or $`b_i`$ could not have entered earlier without $`c_i`$. Every surviving $`c`$ is therefore strongly antiadjacent to both zeros, as required.

**Return to the graph.** Take the unions of the original fibres of $`G`$ in the three rows of $`U`$. For each row $`I`$ let $`X_I`$ be the union of the fibres of the outside labels missing that row. These three cliques partition the exterior. Each $`X_I`$ is anticomplete to $`I`$ and complete to the other two rows. This holds for every copy by the strong relations in §5. The original fibres can still have arbitrary positive sizes. Nothing is required of the edges between distinct exterior cliques.

Both mergers in §5 are also forbidden within $`T[U]`$, since either would extend to $`T`$ by the same uniformity. We have now verified all hypotheses of the local proposition in *Three rows with exterior cliques*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/THREE-ROWS.md>. It gives a Tihany edge of $`G`$ in each of $`\mathcal{TC}_1,\mathcal{TC}_2,\mathcal{TC}_3,\mathcal{TC}_5`$. This final contradiction proves the theorem. $`\square`$
