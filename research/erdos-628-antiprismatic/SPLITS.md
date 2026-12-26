# Prescribed Tihany cliques in ordinary blowups of the Schläfli graph

OpenAI Codex and Cinna Davis · 26 December 2026

Replace each of the 27 vertices of the degree-sixteen Schläfli graph by a clique of arbitrary nonnegative integer size. Between two such cliques put all edges if their labels are adjacent and no edges otherwise. Zero sizes allow every induced support.

**Theorem.** Let $`G`$ be any graph obtained in this way. For integers $`2\le s\le t`$ with $`\omega(G)\lt\chi(G)=s+t-1=k`$, there is an $`s`$-clique $`Q`$ such that
```math
                 \chi(G-Q)\ge t.
```
The part requiring $`s`$ colors can be a clique on exactly $`s`$ vertices. Every connected double-critical graph in this class is complete.

This answers the arbitrary-weight order-two question in the [closing discussion](https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L454-L457) of Qian Peng and Peiwei Wu, [*Prescribed Erdős–Lovász Tihany Splits in Claw-Free, Locally Bipartite, and Small-Stability Graphs*](https://doi.org/10.5281/zenodo.25025160). Their [theorem on finite templates](https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L123-L125) already gives the prescribed partitions for $`s\ge3`$, for unit multiplicities on the support and when three cliques cover the graph. For $`s=2`$, [their table](https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L140-L158) leaves 995 of 5,486 support orbits without a certificate from those tests. We handle arbitrary multiplicities simultaneously. For $`s\ge3`$ we include a direct deduction that gives the clique conclusion and avoids an exhaustive support search.

The general [Erdős–Lovász Tihany problem](https://www.erdosproblems.com/628) is [Problem 2 on page 361 of the 1968 paper](https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1). We make no assertion for arbitrary fuzzy joins, in which edges between certain fibers can be chosen individually.

## 1. Coloring as covering

Use the labels $`a_i,b_i`$ for six indices and $`c_{ij}=c_{ji}`$ for unordered pairs of distinct indices. The lines are the 30 triples $`a_i,b_j,c_{ij}`$ for $`i\ne j`$ and the 15 triples of $`c`$ labels corresponding to perfect matchings on the six indices. Distinct labels are **collinear** if they occur together on a line. The Schläfli graph connects distinct noncollinear labels.

Two collinear points determine one line. An outside point is collinear with exactly one member of each line. Indeed, for the first kind of line, an outside $`a_r`$ is collinear with $`b_j`$ unless $`r=j`$, when it is collinear with $`c_{ij}`$. The rule for $`b_r`$ is symmetric. An outside pair either contains precisely one of $`i,j`$ or is disjoint from the pair, determining which of the three points it sees in the collinearity graph. For a matching line, an indexed $`a`$ or $`b`$ sees the pair containing its index. An outside pair meets two matching edges and misses the third.

It follows that every stable set in a blowup uses at most one copy per label and extends at label level to a line, even if some labels are absent. We call a stable triple a triad. No outside vertex is adjacent in the blowup to a whole triad, including when the outside vertex is a further copy of a member. Thus these graphs are claw-free and have stability number at most three.

Write $`B`$ for the point-by-line incidence matrix and $`w`$ for the vector of sizes. Then
```math
 \chi(G)=k(w)=\min_{x\in\mathbb Z_{\ge0}^{45},\ Bx\ge w}\mathbf1^{\mathsf T}x,\qquad
 \chi_f(G)=f(w)=\min_{x\in\mathbb R_{\ge0}^{45},\ Bx\ge w}\mathbf1^{\mathsf T}x.
```
For the integer formula extend every color to a line, or conversely distribute each label's copies among its covering lines, discarding surplus slots. For the fractional formula use the stable-set dual, maximizing the sum of nonnegative vertex weights subject to weight at most one on each stable set. Average inside each fiber. The common weight per copy at each occupied label, and zero elsewhere, satisfies the line inequalities $`B^{\mathsf T}y\le\mathbf1`$. Conversely such a nonnegative vector gives a feasible weighting with sum $`w^{\mathsf T}y`$. Linear programming duality proves the formula.

The [rounding theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/ROUNDING.md) gives $`\chi(G)=\lceil\chi_f(G)\rceil`$. This also holds for every induced subgraph by reducing the multiplicities. In particular,
```math
                        \chi(G)-\chi_f(G)\lt 1.                     \tag{1}
```

## 2. The edge case

Call a clique $`Q`$ **Tihany** in a graph of chromatic number $`k`$ if its deletion costs fewer than $`|Q|`$ colors. The [Graph Theory LLM Proofs project](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/double_critical_graph_conjecture/output.md#L25-L41) already gives two disjoint stable triples in a noncomplete double-critical graph of stability number three and the bound $`\chi-\chi_f\ge4/3`$. We derive the packing directly from Gallai’s theorem and the line incidence here, then use their [matching and fractional-dual argument](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/double_critical_graph_conjecture/output.md#L75-L89).

Suppose there is no Tihany edge. Then deleting both endpoints of any edge costs exactly two colors. Pass to a vertex-critical induced subgraph of chromatic number $`k`$ by minimizing its order. A Tihany edge there would remain one in the original graph. The resulting graph is the complete join of the subgraphs induced on the components of its complement. Both chromatic number and clique number add, so one factor still has chromatic number strictly above clique number. It is vertex-critical and retains the two-color loss on every edge, by additivity. Write $`H`$ for this factor and $`r=\chi(H)`$.

Since its complement is connected, [Gallai's critical graph theorem, in Stehlík's Corollary 2](https://pagesperso.g-scop.grenoble-inp.fr/~stehlikm/papers/Ste03.pdf#page=1), gives $`|V(H)|\ge2r-1`$. Every vertex has a neighbor by criticality. Delete the endpoints of an edge incident to any prescribed vertex. The remaining $`r-2`$ colors cover at least $`2r-3`$ vertices, so some class is a triad. Thus triads exist and no vertex lies on all of them.

There are two vertex-disjoint triads. Disjoint supporting lines give this immediately. If all supporting lines intersect pairwise and there are at least two distinct lines, they pass through a common label, since an outside point sees only one point of a line in the collinearity graph. That label has at least two copies, or its one copy would belong to every triad. Choose two lines using different copies there. If only one line supports triads, each of its labels has at least two copies and we can again take two disjoint triads.

Between these two triads there is a perfect matching in $`H`$. Indeed if a subset of one triad had fewer neighbors in the other than its own size, it and the nonneighbors in the other would give a stable set of size at least four. By Hall's theorem the matching exists. The two triads have total weight at most two in an optimal fractional dual, so some matching edge has weight at most $`2/3`$. In a coloring of the remaining vertices with $`r-2`$ colors, each class has dual weight at most one. Summing with the edge gives
```math
          \chi_f(H)\le r-2+2/3=r-4/3,
```
contradicting (1) for $`H`$. This proves the edge assertion. A connected noncomplete graph with the double-critical property has $`\chi>\omega`$, since otherwise deleting the endpoints of any edge incident with a vertex outside a maximum clique leaves at least $`\chi-1`$ vertices of the clique. This proves the stated consequence.

## 3. Larger cliques

We give the details because a partition alone need not specify the cardinality of either part. Pass again to a vertex-critical induced subgraph with the same $`k`$. A Tihany clique found there works in the original graph. Write $`G`$ for this critical subgraph and $`\omega=\omega(G)`$ throughout this section. Every such graph is tame in the sense of [Chudnovsky and Seymour, *Claw-free graphs VI*, Theorem 1.2](https://web.math.princeton.edu/~pds/papers/claws6/paper.pdf#page=3). Fill in every missing label once to obtain a connected claw-free supergraph containing a triad. Connectivity follows from the two clique rows, the edges $`a_ib_i`$ and the neighbors of every $`c`$ in those rows. Thus $`k\le2\omega`$, and $`k\ge2s-1`$ implies $`\omega\ge s`$.

We use [Stiebitz’s color-class lemma and the dense-clique consequence of Chudnovsky, Fradkin and Plumettaz](https://arxiv.org/pdf/1309.1020#page=5). If a clique of size $`s`$ costs all $`s`$ colors, each class in a $`(k-s)`$-coloring of the remainder must contain a common neighbor of the clique. Otherwise move each vertex of the deficient class to the color of a clique vertex it misses, using one fewer color overall. In particular a clique whose common neighbors form a clique is Tihany, because otherwise we obtain a $`k`$-clique.

For $`s=3,4`$, assume no $`s`$-clique is Tihany. Then $`\omega\le k-s`$ by Stiebitz’s clique bound in the form of [Longbrake and Tariq, Lemma 2.3](https://arxiv.org/pdf/2406.15164v2#page=5). Here is the argument. Suppose a maximum clique $`X`$ has size $`k-i`$, with $`1\le i\lt s`$. Starting with an $`s`$-clique inside $`X`$, the common-neighbor count just proved gives at least $`i`$ common neighbors outside $`X`$. Fix one such vertex and replace a member of the clique by it. This outsider misses some $`x\in X`$, necessarily outside the initial clique. With $`j\ge1`$ outsiders, keeping the first one, at most $`k-i-(s-j)-1`$ common neighbors are in $`X`$, since $`x`$ is unavailable. Thus at least $`i+1-j`$ more are outside. Replacing one member from $`X`$ at a time reaches $`i+1`$ outsiders. The remaining graph contains the $`k-s+1`$ unused vertices of $`X`$, contradicting the assumed loss.

Apply [Peng and Wu’s edge-extension observation](https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L53-L64) to the Tihany edge $`uv`$ from Section 2. The neighbors of $`u`$ other than $`v`$ that miss $`v`$ form a clique by claw-freeness, of size at most $`\omega-1`$. Since $`d(u)\ge k-1`$, the two endpoints have at least $`k-\omega-1\ge s-1`$ common neighbors. For $`s=3`$ add one. For $`s=4`$ any three common neighbors contain an adjacent pair, again by claw-freeness. In both cases the larger clique remains Tihany because every additional deletion costs at most one color.

Finally let $`s\ge5`$. We use [Peng and Wu’s maximum-clique argument](https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L128-L136). The labels in a maximum clique form a base clique $`P`$, and the maximum clique takes all copies of every label in $`P`$. If $`|P|\le s`$, select $`s`$ of its vertices meeting each fiber. All common neighbors are in these same fibers by maximality, so the selection is Tihany.

To check the remaining case directly, the $`c`$ labels in a clique form an intersecting family of pairs avoiding every index used by its $`a,b`$ labels. Such a family is contained in a star or a triangle. If both rows occur, only $`a_i,b_i`$ with the same index can occur. Consequently a base clique has at most six labels. Up to the row exchange and index permutations, six labels are possible only as follows.

* The entire $`a`$ row.
* Three $`a`$ labels and the triangle of pairs on the remaining indices.
* The pair $`a_i,b_i`$ and a four-edge star on the remaining five indices.

Every outside label misses at least two members of such a six-clique. In the first case an outside $`b`$ misses five and a pair misses two. In the second case an outside $`a`$ misses two pairs, a $`b`$ misses at least two row entries and an outside pair misses either two row entries or one row entry and the opposite triangle edge. In the third case an outside row entry misses one row entry and at least one star edge. A pair using $`i`$ misses both row entries, and any other outside pair misses two star edges. Thus when $`s=5`$ and $`|P|=6`$, one representative from each of any five fibers has all common neighbors within the six fibers. This gives a Tihany clique once more, completing the proof.
