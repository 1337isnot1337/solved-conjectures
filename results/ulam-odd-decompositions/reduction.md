# Two configurations in the logarithmic range

Here we prove the [common-piece lower bound](README.md) for two simple r-graphs A and B on n vertices with m edges each. Throughout use the [alignment lemma's parameters](alignment.md),
```math
 r=2d+1,\quad d\ge2,\quad q=d+1,\quad L=\log n,\quad
 m=n^d t^q,\quad n^{1/r-\epsilon}\le t\le(nL)^{1/r},\quad
 h=\lceil tL\rceil,\quad D=1+\log(nL/t^r).
```
All implicit constants can depend on d. We will find a common piece of $`\gg tL/D`$ edges. Suppose there is no common piece of h edges.

## Basic restrictions

Write $`\Delta_j(H)`$ for the maximum number of edges through j given vertices. The link of a set consists of the edges containing it, with the set itself removed. Identifying two j-sets of largest degree and aligning the remaining vertices uniformly gives
```math
 \Delta_j(A)\Delta_j(B)\le h n^{r-j}.
 \tag{1}
```
Indeed the expected overlap through the identified set is the product of the two degrees divided by $`\binom{n-j}{r-j}`$.

A sunflower of size b and kernel size i consists of b edges containing a common i-set, with pairwise disjoint nonempty remainders called petals. Size zero for the kernel gives a matching. Call i available in a system if it has such a sunflower of size h. The two lists of available sizes are disjoint. For each unavailable size i, fix for every i-set a cover of its link by at most rh points, using the vertices of a maximal matching. Thus when we have specified i points of an edge, we can choose another from this cover. At any unrestricted step we have at most n choices.

Interchange the systems if necessary so zero is unavailable in B. Its cover gives $`\Delta_1(B)\ge m/(rh)`$. Consequently (1) gives
```math
 \Delta_1(A)\ll m h^2 n^{2d}/m^2
 \ll m L^2/t^{2d}.
 \tag{2}
```
Deleting any $`O(h)`$ vertices of A therefore loses $`o(m)`$ edges.

We use [Bradač, Bucić and Sudakov, Theorems 1 and 2](https://arxiv.org/pdf/2110.11319v2#page=2). An r-graph with no b-petal sunflower of kernel size d has at most $`O(n^d b^q)`$ edges. A $`2d`$-graph avoiding kernel size $`d-1`$ at b petals has at most $`O(n^d b^d)`$ edges. We also use the following precise feature of their balanced proof, [pp. 3–6](https://arxiv.org/pdf/2110.11319v2#page=4). If a rule takes each d-subset of the r positions to some position outside it, then some d positions generate all r by repeated applications of that rule. Indeed the proper closed sets, if they covered all d-subsets, would form the forbidden system in their Lemma 7. There are only a bounded number of rules for fixed r.

## First case. B has no very high vertex degree

Suppose
```math
 \Delta_1(B)\le m L^{d+2}/t .
```
Put $`p=\lceil L^{2d+8}\rceil`$. In B attempt to choose $`b=\lceil2h/p\rceil`$ successive sunflowers of p petals with d-point kernels. Require disjoint kernels and require the new petals to avoid every previously used vertex. The new kernel may meet previous petals. If we succeed, discard each old petal struck by a later kernel. At most db petals are lost, since all petals were disjoint. We obtain a disjoint union with at least h edges. A can realize the same union. At each step (2) and the balanced bound give another p-petal sunflower of kernel size d outside the $`O(h)`$ vertices already used. This is a contradiction.

At failure let T be all used vertices and U the used kernel vertices, so $`|T|=O(h)`$ and $`|U|=O(h/p)`$. Deleting U from B costs $`o(m)`$ edges by the case hypothesis. For any d-set avoiding U, the link restricted to petals outside T has a cover of at most rp points. Thus each d-set of each surviving edge has a further point of the edge in T or in its own small cover.

Order the r positions of each surviving edge, assigning to every d-subset of positions one such further position. For each fixed rule use a generating d-set from the balanced proof. There are at most $`n^d`$ initial choices. Each of the q subsequent choices has $`O(h)`$ possibilities, and only $`O(p)`$ if it is outside T. Hence at most
```math
 O(n^d h^{q-1}p)=o(m)
```
edges have fewer than q points in T. Only $`O(h^{q+1}n^{d-1})=o(m)`$ have more. Keep the q-sets Q in T with at least $`c_0 n^d/L^q`$ completions outside T, taking $`c_0>0`$ small enough that the discarded sets account for less than $`m/4`$ edges. There are $`\gg t^q`$ retained q-sets since each has at most $`n^d`$ completions.

### The small system and the projection

This Q satisfies the three hypotheses on the small input in the alignment lemma. The first two follow from $`|T|=O(h)`$. For the third, trim to $`\asymp t^q`$ edges. Fewer than $`c_1 t`$ vertices have degree above $`C_1 t^d`$ for arbitrarily small fixed $`c_1>0`$ by choosing $`C_1`$ sufficiently large. Edges entirely on those points account for at most $`(c_1t)^q`$ edges. On each other edge designate a low-degree endpoint. Randomly assign the vertices to q parts, keeping transversal edges whose designated endpoint is in the row part. Some choice keeps a constant fraction. Delete rows of degree below $`c_2 t^d/L`$ with $`c_2>0`$ small, losing at most $`|T|c_2t^d/L`$ edges. This gives condition 3.

For any $`q\le j\le r-1`$, B contains $`\lceil h/p\rceil`$ vertex-disjoint p-petal sunflowers of kernel size j. First choose that many disjoint q-sets of Q greedily. Previously used points meet only $`O((h/p)h^{q-1})=o(t^q)`$ edges of Q. For each chosen set use its d-uniform family of completions outside T. Deleting $`O(h)`$ previously used outside points costs $`O(hn^{d-1})=o(n^d/L^q)`$ completions. Some $`(j-q)`$-set lies in $`\gg n^{r-j}/L^q`$ remaining completions by averaging. The link there has a matching of size p, since otherwise its cover gives at most $`O(pn^{r-j-1})`$ edges. This also applies when the added set is empty.

For each j in this range take a maximal disjoint collection of these sunflowers in the current A and remove all their vertices. There are fewer than $`\lceil h/p\rceil`$ flowers at each stage, by the preceding paragraph and the absence of an h-edge common piece. Thus by (2) we retain $`m-o(m)`$ edges. In the remainder every q-set has degree at most $`(rp)^d`$, by the cover procedure at the d successive sizes q through $`r-1`$ with threshold p.

Pass to an r-partite subgraph of the remainder with $`\gg m`$ edges by a random partition. Project its edges onto the first q parts. Group the resulting q-tuples by their number of completions in the last d parts, in ranges $`[z,2z)`$ for powers of two z. Some group R contains $`\gg m/z^2`$ tuples, since $`\sum_{i\ge0}2^{i+1}/2^{2i}=4`$. Label each such tuple by the union of the vertex sets of its completions. There are at most $`2dz`$ labels per tuple. With $`q-1`$ positions and a label fixed, at most $`(rp)^d`$ tuples are possible by the q-degree bound. This verifies the remaining hypotheses of the alignment lemma for fixed K large enough.

### Restoring the last d points

The lemma gives $`\gg tL/(D+2\log z)`$ corresponding q-sets, with disjoint label sets in R. Keep at most h of them. Among the completions of each tuple in A we can find $`\gg z^{1/d}`$ edges forming a sunflower of some kernel size between zero and $`d-1`$. This is the ordinary sunflower lemma. Indeed a family avoiding b petals at all sizes has at most $`d!(b-1)^d`$ edges by the matching cover and induction on d. Use one edge with empty kernel for small z.

Use the corresponding q-set in B and its many completions to realize the same sunflower. The averaging argument for j above works with any fixed power of L in place of p, even avoiding $`O(h L^K)`$ previously used outside points. Consequently different q-sets have disjoint added vertices in each system. The isomorphism on selected q-sets extends to all chosen edges. Their number is
```math
 \gg \frac{t L z^{1/d}}{D+2\log z}\gg \frac{tL}{D},
```
because $`D\ge1`$ and $`1+2\log z=O_d(z^{1/d})`$.

## Second case. B has a very high vertex degree

Suppose $`\Delta_1(B)>m L^{d+2}/t`$. Then B has at least $`d+1`$ available sizes. Otherwise at least d positive sizes would be unavailable, so extending any vertex costs at most $`n^d(rh)^d`$ choices, contradicting the hypothesis for large n. Also d is available in B. Otherwise every vertex link avoids h-petal sunflowers of kernel size $`d-1`$, contradicting the quoted $`2d`$-uniform bound.

### Identifying the available sizes

Write X for the available sizes of A. Then $`|X|\le d`$ and $`d\notin X`$. Also $`0\in X`$, since otherwise $`m\le rh\Delta_1(A)`$ contradicts (2). We claim
```math
 X=\{0,1,\ldots,d-1\}.
 \tag{3}
```

As in the balanced proof, order the r positions of each edge of A. For each set of positions of an unavailable size, specify another position whose vertex is in the chosen link cover. A fixed system of rules holds on $`\gg m`$ edges by pigeonholing. Write $`\mathop{\mathrm{cl}}(S)`$ for closure of a set S of positions under the rules, adding each specified position when all its premises are present. Proper closed sets have sizes in X, and intersections of closed sets are closed. A generator is a set whose closure is the whole ground set. Every generator has size at least d, since otherwise these edges could be counted in at most
```math
 n^{d-1}(rh)^{q+1}=o(m)
```
ways. Starting at the closure of the empty set, add any position outside the current closure and close again, continuing to the whole set. This takes at least d steps and at most $`|X|`$ steps by strict increase. Thus $`|X|=d`$, and every such chain has the same list of proper sizes, beginning at zero.

Take a generator S of d positions. For each $`I\subseteq S`$ put
```math
 F_I=\bigcap_{x\in S\setminus I}\mathop{\mathrm{cl}}(S\setminus\{x\}),
```
with the empty intersection the full ground set. Since S is minimal, $`F_I\cap S=I`$. Along any maximal chain of subsets of S the corresponding closed sets therefore increase strictly. Their sizes for proper I exhaust X, so $`|F_I|`$ depends only on $`|I|`$. For any position u outside S, membership $`u\in F_I`$ is equivalent to $`J_u\subseteq I`$, where $`J_u`$ consists of x in S for which $`u\notin\mathop{\mathrm{cl}}(S\setminus\{x\})`$. No such $`J_u`$ is empty. The number of u with $`J_u=J`$ depends only on $`|J|`$, by induction on that size using
```math
 |F_I|-|I|=\sum_{J\subseteq I}|\{u\notin S:J_u=J\}|.
```

There are only $`d+1`$ outside positions. Any layer with $`2\le |J|\le d-2`$ costs at least $`\binom d2>d+1`$ positions when that range exists. A layer of size 1 or $`d-1`$ costs d positions, so at most one such layer occurs, with multiplicity one. A layer of $`(d-1)`$-sets gives $`|F_I|=d`$ at $`|I|=d-1`$, impossible. This covers the singleton layer too if $`d=2`$. A singleton layer for $`d\ge3`$ gives second proper size two. Starting the closure chain with any one position shows that every singleton closure has size two. Two such closures meeting in a point must both contain its two-point closure and hence coincide. They cannot partition r odd positions into pairs. Thus only $`J_u=S`$ occurs and (3) follows.

It follows that all the sizes zero through $`d-1`$ are unavailable in B and all sizes d through $`r-1`$ are unavailable in A. In particular, counting extensions by the link covers,
```math
 \Delta_j(A)\le
 \begin{cases}
 n^{d-j}(rh)^q & 0\le j\le d,
 \\ (rh)^{r-j} & d\le j\le r .
 \end{cases}
 \tag{4}
```
Also $`\Delta_q(A)\ge m/(n^d rh)`$, by taking any d points of each edge and then a vertex from their link cover. Hence (1) implies
```math
 \Delta_q(B)\ll n^d L^2/t^{d-1}.
 \tag{5}
```

### Many usable d-sets in A

For each d-set S in A let P be its chosen link cover of size at most rh. Call S good if
```math
 \sum_{y\in P}\min\{\deg_A(S\cup\{y\}),t^d\}\ge c t^q
 \tag{6}
```
for a sufficiently small constant c. At least $`m/2`$ edges contain a good S. To see this, discard all edges containing any good S. For each remaining d-set discard also every edge through it and a point of its cover of original degree with S below $`t^d`$. These extra deletions cost at most $`c n^d t^q=c m`$ by failure of (6). Every remaining d-set now has a link cover of fewer than ct points, namely the cover vertices of degree with S at least $`t^d`$. Thus the balanced bound leaves at most $`O(n^d\lceil ct\rceil^q)`$ edges. Taking c small proves the assertion. By (4) there are $`\gg n^d/L^q`$ good d-sets.

For any fixed $`0\le i\lt d`$ we can therefore fix an i-set I in at least $`\gg n^{d-i}/L^q`$ good sets. Even after forbidding any $`O(h)`$ vertices outside I, we can find such a good S avoiding them and still satisfying (6) in the remaining system with $`c/2`$. Indeed at most $`O(h n^{d-i-1})`$ sets hit the forbidden vertices. The total number of lost edges through I is at most $`O(h n^{d-i-1}(rh)^q)`$ by (4), and each contributes a bounded amount to the sum of all losses in (6). This is $`o((n^{d-i}/L^q)t^q)`$.

The residual link Q of such an S meets the hypotheses on Q in the alignment lemma. The sum in (6) counts an edge at most q times, and (4) gives the degree bounds. Starting with S, every edge can be extended by j successive choices in link covers of size at most rh. This gives at most $`(rh)^j`$ j-sets covering the link edges as required in condition 2. For condition 3, at each remaining $`y\in P`$ select up to $`\lfloor t^d\rfloor`$ incident link edges, taking as many as possible. By (6) there are $`\gg t^q`$ such selections. Keep one designation per edge, losing a factor at most q. Randomly assign q parts, retaining transversal edges with the designated point in the row part as before. At most rh rows are used. Removing those of degree below a sufficiently small constant times $`t^d/L`$ gives condition 3. Independently, (4) shows the link has a matching of size $`\gg t/L^d`$, by covering its edges by the endpoints of a maximal matching.

### Selecting and combining the d-sets of B

The first d positions of each edge of B can be selected successively from covers of size at most rh. Assign each edge to its resulting d-set, giving at most $`(rh)^d`$ sets. Retain the sets assigned at least
```math
 m/(2(rh)^d)\gg n^d t/L^d
```
edges each. Together they receive at least $`m/2`$ edges. In each of their links, avoiding any $`O(h)`$ other points costs at most
```math
 O(h\Delta_q(B))=O(n^d L^3/t^{d-2})=o(n^d t/L^d)
```
edges by (5), since $`d\ge2`$. Each such residual link thus has a matching of size $`\gg t/L^d`$, by the trivial vertex-degree bound $`n^d`$ and a maximal matching.

If there are at least $`L^{d(d+3)}`$ retained sets, the ordinary sunflower lemma gives $`\lceil L^{d+2}\rceil`$ of them meeting in a common kernel of some size $`i\lt d`$, with disjoint remainders. Choose the corresponding I in A as above. For each d-set of this sunflower take a fresh good S containing I in A, avoiding all previously used points off I. In B exclude from the current link all other sunflower vertices outside its own d-set as well as the previously used link vertices. In both links take equally sized matchings, restoring the respective d-sets. This gives corresponding pieces which intersect one another only in the common i-set on each side and hence combine into one common piece. Stop at h edges. All exclusions are $`O(h)`$ and the product of the number of sets and the matching guarantee exceeds h for large n. This contradicts the initial assumption.

Otherwise, order the retained sets by decreasing assigned counts. For some $`1\le j\le L^{d(d+3)}`$ the first j each have at least $`m/(4j^2)`$ assigned edges, since $`\sum_{j\ge1}1/(4j^2)\lt 1/2`$. Among these j take a sunflower of $`\gg j^{1/d}`$ sets, allowing one set and empty common kernel if j is small. Repeat the preceding construction, now using the alignment lemma on the two links instead of matchings. The residual B link has $`\gg n^d t^q/j^2`$ edges and a q-partite subgraph with a constant fraction of them, by a random partition. Use this as R with empty labels and $`z=j`$. The exclusions are again $`O(h)`$ as we stop or trim upon reaching h. Otherwise, summing the edge counts with the same map on the common i-set gives
```math
 \gg j^{1/d}\frac{tL}{D+2\log j}\gg \frac{tL}{D}.
```
This completes the proof in the second case and hence in the whole logarithmic range.
