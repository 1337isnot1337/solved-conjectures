# Quantitative separators without a degree bound

**Research draft of 12 December 2026, worker eg05.** This is a partial consequence for [Erdős problem 64](https://www.erdosproblems.com/64). It uses the [variable-expansion argument](VARIABLE-EXPANSION.md) and its [network supplement](VARIABLE-EXPANSION-POLES.md). There has been no independent review or Lean verification.

Call a simple cycle **dyadic** if its length is a power of two. Say a nonempty finite simple connected graph is a **two-defect obstruction** if it has minimum degree at least two, at most two vertices of degree two and no dyadic cycle. Thus a connected counterexample to the original question would qualify. Whether such an obstruction with one or two degree-two vertices exists is a separate, stronger test.

**Theorem C.** For any fixed $`0\lt\eta\lt1`$ there exist $`c,C>0`$ such that for every two-defect obstruction $`G`$ of sufficiently large order $`n`$ at least one of the following holds.

1. There is a two-defect obstruction of order at most $`n^\eta`$.
2. For every integer $`1\le K\le n`$ one can remove at most $`Cn/K^c`$ vertices of $`G`$ so that every remaining component has order at most $`K`$.

The first possibility in the proof comes from a small piece, possibly after a local modification. It need not be an induced subgraph and it might have minimum degree two. The second conclusion applies in particular to a least-order two-defect obstruction for $`\eta\lt1`$. For that input it gives treewidth $`O(n^{1/(1+c)})`$, by taking $`K=\lceil n^{1/(1+c)}\rceil`$ and using a bag consisting of the removed set together with each component, joined to a central bag of the removed set. Minimality just among graphs of minimum degree three would not suffice for this deduction.

**Theorem D.** For some absolute $`\gamma>0`$, if a two-defect obstruction of sufficiently large order $`n`$ has vertex expansion $`h\ge n^{-\gamma}`$, $`h\le1`$, it yields a two-defect obstruction on at most $`\lfloor 2/h\rfloor +2`$ vertices.

The output of Theorem D still depends on $`h`$. These theorems do not exclude all finite orders or settle the original problem.

## Prior results and the change needed here

The qualitative vertex fragmentation alternative, the use of equal-length links and the construction on hanging components are due to **EvanDashRust** in [UnrestrictedSmallSeparators](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/UnrestrictedSmallSeparators.md) and [UnboundedVertexExpanders](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/UnboundedVertexExpanders.md). The latter gives a fixed-expansion form of Theorem D. For **fixed** expansion the same project also gives a bounded comparison that retains minimum degree three, in [UnrestrictedExpanderFullComparison](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/UnrestrictedExpanderFullComparison.md). Its output is stronger in that respect. See the [search record](VARIABLE-EXPANSION-SOURCES.md) for further context.

A direct loss estimate charging every neighbor of every removed vertex introduces a factor of the remaining maximum degree. With the large-average-degree bound alone, the usual averaging over degree cutoffs then need not give a polynomial scale. Here we leave the neighbors in place. In a large 2-connected block we charge a vertex only if it sees two degree-two neighbors. The neighbors have degree two **in the block**, so the conflicts at their common neighbors can be packed at constant cost. The argument also needs a version of the network criterion allowing both ends of a link to be exceptional. Finally we charge the actual logical vertices where an attempt to build an interval fails. This avoids multiplying all boundary losses by the maximum size of a link.

## 1. A local network criterion

Use the definitions in [the network supplement](VARIABLE-EXPANSION-POLES.md). In a graph call a vertex bad if it has at least two distinct neighbors of degree two. We first test badness inside a network $`F`$ by counting only its **internal** degree-two vertices as neighbors. The terminals themselves may be bad.

**Lemma 1.** Suppose $`F`$ has no 4-cycle or 8-cycle, its terminal lengths are all congruent modulo an integer $`g>2`$, and none of its internal vertices is bad. Then it is either a single path of at most three edges, or it consists of internally disjoint paths of length three in parallel between its terminals. In the latter case with more than one path, both terminals are bad.

This is a variant of [EvanDashRust's ApexMarkedStrands](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/ApexMarkedStrands.md). We give the argument, including an alternative to the three-edge-cut decomposition in its 3-connected step.

**Proof.** Any path used as a whole link has length at most three if all its internal vertices have physical degree two. Three consecutive such vertices would make the middle one bad. If the network is not just a path, take a deepest parallel or 3-connected node of its rooted decomposition. Every noncap link there is now a path of this kind. Call a link stretched if it has length two or three. No two stretched links are incident to a common vertex internal to the original network. The congruence condition passes to this node.

In the parallel case all lengths coincide since they belong to $`\{1,2,3\}`$ and are congruent. Repeated length one violates simplicity and repeated length two gives a 4-cycle. Repeated length three forces both terminals of the node to be terminals of the original network, by badness. This node must be the root. Indeed a series or 3-connected parent gives a child at least one terminal internal to the original network, and consecutive parallel nodes are excluded.

In the 3-connected case let the node have terminals $`x,y`$. In its simple skeleton take two internally disjoint $`x,y`$-paths avoiding the cap with minimum total number of links, denoted by $`P,Q`$. By the [weighted lemma](VARIABLE-EXPANSION-POLES.md), more precisely its proof for every edge off this pair away from the terminals, all such edges $`e`$ satisfy $`2w(e)=0`$ modulo $`g`$. Hence they are stretched.

Every internal vertex of either path has at least one extra incident link, necessarily away from the terminals by minimal total length. Every vertex outside both paths also has at least one link to a nonterminal by simplicity. Thus each nonterminal has exactly one such extra link, since it cannot be incident with two stretches. All other links are real unit edges. A vertex outside the pair would be joined to both terminals by unit edges, since it has degree at least three and only one nonterminal incidence. Its two-edge path would shorten the pair unless both paths already had length two. In that case their four unit edges would give a 4-cycle. Consequently the pair spans the skeleton.

An extra link cannot be a chord of either path as that too would shorten the pair in the skeleton. Thus the stretched links form a perfect matching between the path interiors and the two paths have the same length $`l`$. Number the interiors on both sides from $`1`$ through $`l-1`$ starting at $`x`$. If the link at $`i`$ of $`P`$ goes to $`j`$ of $`Q`$ with length $`w_i`$, the two paths each crossing it once in opposite directions give

```math
w_i\equiv i-j\equiv j-i\pmod g.
```

An adjacent inversion in this matching would have $`i`$ going to $`j`$ and $`k=i+1`$ going to $`b\lt j`$. Cross the link at $`i`$, go backwards on $`Q`$ to $`b`$, cross to $`k`$ and finish forward on $`P`$. This simple path differs in length from $`l`$ by

```math
i-k+j-b+w_i+w_k\equiv 2(i-k)=-2\pmod g,
```

an impossibility. The matching is increasing, hence is the identity. Now $`w_i\equiv0`$ forces $`g=3`$ and all stretches have length three. If there is just one, the two unit paths form a 4-cycle. Two consecutive stretches and their joining unit edges form an 8-cycle. This excludes the 3-connected node and proves the lemma. $`\square`$

## 2. Failure of interval construction gives a small separator

The notation $`O_r(1)`$ continues to mean polynomial in $`r`$ with absolute coefficients and exponent. For a graph $`B`$ let $`z(B)`$ count its bad vertices using all degree-two neighbors.

**Lemma 2.** Let $`B`$ be a 2-connected dyadic-free $`\beta`$-vertex-expander of order $`N`$, with $`r\ge\max\{3,1/\beta,\Delta(B)\}`$. There is a set of at most

```math
2z(B)+O_r(\log^9(2N))
```

vertices whose removal leaves components of order at most $`\lceil 4r/\beta\rceil`$.

**Proof.** For $`N`$ bounded by any fixed polynomial requirement in the following argument, include all vertices, increasing the polynomial in the conclusion. Otherwise run [Sections 2 and 3 of the supplement](VARIABLE-EXPANSION-POLES.md) in $`B`$. We impose no bound on its number of degree-two vertices. That bound was used only to ensure a real edge in the central skeleton when all its slots were rigid. Try to build every offer with the same sizes and losses as in that proof, using a real edge whenever there is one and no nonrigid slot. If all offers are produced, the final interval contains a power of two for large enough polynomial order, which is impossible. Thus at one operation the fresh block $`B'`$ has a central 3-connected skeleton $`R`$ consisting exclusively of rigid nontrivial slots. Specifically $`B'`$ misses at most $`K=O_r(\log^6(2N))`$ vertices of $`B`$ and has expansion at least $`\beta/(2r)`$. The interiors of all its slots separately have order at most $`\lceil4r/\beta\rceil`$. Even in the absence of the degree-two bound, a real edge on the central skeleton would supply the peripheral-cycle offer exactly as before. The size bound $`|B'|\le (1+r\lceil4r/\beta\rceil)|R|`$ suffices for that step.

There are at most $`rK`$ newly degree-two vertices of $`B'`$, each with just two neighbors there. Consequently $`z(B')\le z(B)+2rK`$. At most $`z(B')`$ slots have a bad vertex in their interior by disjointness. At a logical vertex which is not bad, every incident slot without a bad interior vertex must be a single stretched path by Lemma 1, since there is no real edge and the parallel case requires bad terminals. Its first internal vertex has degree two in $`B'`$. Thus there is at most one such incidence. The logical minimum degree is at least three, so every logical vertex that is not bad uses at least two incidences from slots containing a bad vertex. Counting those incidences gives at most $`z(B')`$ such logical vertices. With the bad ones, $`|R|\le2z(B')`$. Delete the vertices of $`R`$ and the vertices missing from $`B'`$. The components now lie inside slot interiors, as required. $`\square`$


## 3. Counting the damage at removed vertices

We use the consequence of [Liu and Montgomery, Corollary 1.3](https://arxiv.org/abs/2010.15802v2) that every dyadic-free simple graph of order $`t`$ has at most $`A t`$ edges for an absolute $`A`$.

**Link count.** Let $`X`$ be a set of vertices in a dyadic-free graph. Paths of the same power-of-two length $`d\ge2`$ between members of $`X`$, with nonempty pairwise disjoint interiors outside $`X`$, number at most $`A|X|`$. The endpoints of any such path are distinct. A simple return of length at least four to one endpoint would already be forbidden. Two paths with the same unordered ends would make a cycle of length $`2d`$. The simple auxiliary graph on $`X`$ with one edge per path is itself dyadic-free, since every simple cycle there lifts to one with length multiplied by $`d`$. This proves the count.

**Lemma 3.** Let $`G`$ be a two-defect obstruction and $`X`$ a set of removed vertices. Consider any collection of components $`J`$ of $`G-X`$ that have vertex expansion at least $`\alpha`$ and maximum degree at most $`D`$, where $`0\lt\alpha\le1`$ and $`D\ge3`$. Let $`M\ge2`$ bound their orders and let $`t`$ be the number of components considered. Write $`r=\max\{3,D,1/\alpha\}`$. Either there is a two-defect obstruction of order at most $`\lfloor1/\alpha\rfloor+2`$, or deleting a further

```math
O\big(1+|X|\log(2/\alpha)\big)+t\, O_r(\log^9(2M))
```

vertices from these components leaves parts of order $`O_r(1)`$. In the first term the constant is absolute, independent even of $`D`$. All conclusions refer to true vertices and induced subgraphs of $`G`$, except for the possible smaller obstruction.

**Central blocks.** Components of polynomially bounded order can be removed in their entirety in the second term. In each other $`J`$ choose the centroid block $`B`$ as in [Section 1 of the first note](VARIABLE-EXPANSION.md). That argument used original 2-connectivity only to bound the number of parts attached to the block. Here we keep all of them for a separate count. At each $`v\in B`$ let $`U_v`$ be the union of all components outside $`B`$ attached to $`v`$. The centroid property bounds the union by half the order of $`J`$. Its only neighbor in $`J`$ outside it is $`v`$ when it is nonempty. Thus $`|U_v|\le1/\alpha`$. A cut vertex cannot itself be a centroid, since its at most $`D`$ small branches could then have order at most $`D/\alpha`$ in total. A bridge block cannot be the centroid for the same size reason. The centroid block is 2-connected, has order at least $`|J|/(1+1/\alpha)`$, and has expansion at least $`\alpha/D`$ by the lifted edge cut.

We bound the **number of supports** $`v`$ with $`U_v\ne\varnothing`$, summing across the entire collection. Each set $`U_v\cup\{v\}`$ is private to its support. At most two nonempty groups have an original degree-two vertex inside $`U_v`$. If a vertex inside $`U_v`$ meets two vertices of $`X`$, choose a length-two link through it. Such groups number at most $`A|X|`$.

In any remaining nonempty group each internal vertex has degree at least three in $`G`$ and has at most one neighbor in $`X`$. In the connected graph induced by $`U_v\cup\{v\}`$, mark the vertices of $`U_v`$ that have a neighbor in $`X`$. Only marked vertices can fall below degree three inside $`U_v`$, and they still have degree at least two in the group. When at least two vertices are marked, add one fresh vertex adjacent to them all. Do nothing for zero or one mark. This is the hanging-group construction of EvanDashRust.

If this graph has no dyadic cycle it yields a two-defect obstruction. With the new vertex the only possible defects are it and $`v`$. Without it only the possible single mark and $`v`$ need attention. If $`v`$ is a leaf, delete it. In the case with the new vertex its neighbor formerly had degree at least three, so at worst becomes another degree-two vertex. Without the new vertex, if the neighbor itself becomes a leaf it must be the unique mark, so delete it also. The next neighbor formerly had degree at least three and now has degree at least two. These leaf deletions leave a nonempty connected graph and at most two degree-two vertices. Its order is at most $`\lfloor1/\alpha\rfloor+2`$.

Otherwise a dyadic cycle must use the new vertex. Replace its two incident edges in that cycle by the actual edges to $`X`$. Coincident ends would give a physical dyadic, hence cannot occur. The result is a link with interior in $`U_v\cup\{v\}`$ and the same length. Its length is at most $`\lfloor1/\alpha\rfloor+2`$. Applying the link count for each possible power of two bounds the number of remaining supports. Unless the small obstruction has already been obtained, the sum of the numbers of supports is therefore

```math
O\big(1+|X|\log(2/\alpha)\big).
```

**Common neighbors.** A degree-two vertex of $`B`$ other than a support or an original degree-two vertex must meet $`X`$. Give each such vertex a chosen neighbor in $`X`$. Call these degree-two vertices marked. The omitted degree-two vertices can account for at most twice their number of bad vertices, by their degree in $`B`$. For every bad vertex not yet accounted for $`w`$ choose a pair of its marked neighbors $`u,v`$. The triple $`u,w,v`$, extended at each end to the chosen neighbors in $`X`$, gives a length-four link. Coincident ends would give a physical 4-cycle. Each block vertex occurs in at most three triples, once as a center and at most twice as a neighbor because only degree-two vertices are used as neighbors. A greedy packing therefore takes at least a seventh of the triples disjointly. Summing over all blocks and applying the length-four link count gives

```math
\sum_B z(B)=O\big(1+|X|\log(2/\alpha)\big).
```

This estimate uses no bound on how many block vertices may have the same neighbor in $`X`$.

Apply Lemma 2 in each block with parameter at most $`r^2`$. Every residual piece of the block has polynomial order in $`r`$, and each of its vertices has a hanging group of order at most $`1/\alpha`$. Groups whose supports are removed have order at most $`1/\alpha`$ as well. The counts above prove Lemma 3. $`\square`$

## 4. Removing the degree bound

**Proof of Theorem D.** Fix $`\gamma>0`$ sufficiently small and delete as $`X_0`$ all vertices of degree greater than $`n^{4\gamma}`$. Then $`|X_0|\le2An^{1-4\gamma}`$. Prune the seed $`X_0`$ by the elementary expansion argument of [Section 1 of the first note](VARIABLE-EXPANSION.md). The pruning estimate needs only vertex expansion. Its hypothesis $`|X_0|\le h^2n/100`$ holds for large $`n`$. Take all missing vertices as $`X`$, so that $`|X|=O(n^{1-3\gamma})`$ and $`J=G-X`$ is an $`h/2`$-expander of order at least $`3n/4`$ and maximum degree at most $`n^{4\gamma}`$.

Use Lemma 3 with $`\alpha=h/2`$ on this single component. In the absence of the claimed smaller obstruction the deletion cost is at most

```math
O(n^{1-3\gamma}\log(2n))+O(n^{4C_0\gamma}\log^9(2n))
```

and the remaining pieces have order $`O(n^{4C_0\gamma})`$, for some absolute $`C_0`$. Choose $`\gamma`$ so that $`4C_0\gamma\lt 1/2`$ and $`\gamma\lt1/4`$. This cost is $`o(hn)`$, and all pieces are smaller than a quarter of $`J`$. A union of them of order between a quarter and half the order of $`J`$ has all its external neighbors in the deleted set, contradicting expansion. This proves Theorem D. $`\square`$

**A reduction of the size scale.** In a two-defect obstruction of order $`n`$, suppose a set of $`x`$ vertices has already been removed and all components have order at most $`M`$. Take $`M`$ large. We show that, unless a two-defect obstruction on at most $`\lfloor M^\delta\rfloor+2`$ vertices has been obtained, we can reduce the order bound to $`\sqrt M`$ at total deletion cost including the previous set of at most

```math
C_1\log^2(2M)\big(1+x+nM^{-\delta}\big).
```

The positive constant $`\delta`$ can be chosen as small as desired and $`C_1`$ is absolute once it is fixed.

Remove all vertices of original degree greater than $`M^\delta`$, costing at most $`2AnM^{-\delta}`$. Set $`\alpha=M^{-\delta}`$. In any current component of order greater than $`\sqrt M`$ lacking $`\alpha`$-expansion, take a witnessing set of order at most half the component order and remove its external neighborhood in the component. For each such operation charge less than $`\alpha`$ per vertex of the witnessing set. Each charged vertex either disappears subsequently or lies thereafter in a component at most half the former size. Hence the number of charges per vertex is at most $`1+\log_2 M`$. The entire new removed set $`X`$, including the old removals, has size at most

```math
x+O(nM^{-\delta}\log(2M)).
```

At termination at most $`n/\sqrt M`$ components have order greater than $`\sqrt M`$. They meet the hypotheses of Lemma 3 with $`r=M^\delta`$. The total cost beyond $`X`$ in the second outcome is at most

```math
O\big(1+|X|\log(2M)\big)
+O\big(n M^{-1/2+C_2\delta}\log^9(2M)\big)
```

and each resulting component has order at most $`C_2 M^{C_2\delta}`$, enlarging the absolute $`C_2`$ if needed. Choose $`\delta`$ so $`(C_2+1)\delta\lt1/4`$. This proves the scale reduction.

**Proof of Theorem C.** Choose $`\delta\lt\eta/2`$ also. At every scale $`M\le n`$ the small obstruction, if produced, has order at most $`n^\eta`$ for sufficiently large $`n`$. Suppose none is produced. Start at $`M=n`$ with no deletions and replace $`M`$ by $`\sqrt M`$ until it is at most $`K`$. Take $`c=\delta/2`$. For sufficiently large scales, if $`x\le nM^{-c}`$, the displayed scale cost is at most

```math
3C_1\log^2(2M)nM^{-c}\le nM^{-c/2}.
```

This is the required invariant at the next scale. At the stopping scale $`M`$ we have $`M\le K`$ and, unless no step was taken, $`M>\sqrt K`$. Thus the number of deletions is bounded by $`n K^{-c/2}`$. Use the exponent $`c/2`$ in the theorem. For $`K`$ below the fixed large-scale threshold delete all vertices and increase the constant. This gives the assertion for every $`K`$. $`\square`$

## 5. An edge bound with no smaller-obstruction alternative

The bounded-degree version can keep track of exceptional vertices **additively**, even in a subgraph of a larger host. For comparison see EvanDashRust's [BoundedDegreeShoreReturns](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/BoundedDegreeShoreReturns.md), [TwoConnectedGeneralSocket](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/TwoConnectedGeneralSocket.md) and [SmallSeparatorConsequence](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/SmallSeparatorConsequence.md) for qualitative fragmentation arguments. Here it helps to split the large blocks themselves and count all incidences at cut vertices at once.

Use the block-cut forest, with a block also for every bridge or isolated vertex. A leaf block means a block node of degree exactly one in this forest. Do not count a component consisting of a single block as a leaf.

**Theorem E.** There are absolute constants $`c,C>0`$ such that the following holds for every finite simple dyadic-free graph $`H`$ of order $`n`$ and every integer $`K\ge1`$ with $`\Delta(H)\le K^c`$. Let $`b`$ count its vertices of degree at most two and $`l`$ its leaf blocks. There is a set of at most

```math
C(b+l+nK^{-c})
```

edges of $`H`$ whose removal leaves no component larger than $`K`$.

In particular, if $`H`$ is any dyadic-free subgraph of a 2-connected graph of minimum degree three, the same estimate holds with $`b+l`$ replaced by the number $`p`$ of missing host incidences at vertices of $`H`$, adjusting $`C`$. Indeed, $`b\le p`$ and every leaf block has a missing incidence at a noncut vertex, since otherwise its attachment would disconnect the host. Those interiors are disjoint. The host may have dyadics and may have larger maximum degree.

**Proof.** Take $`\delta>0`$ small enough that any 2-connected block of sufficiently large order $`m`$ with maximum degree at most $`m^\delta`$ and vertex expansion at least $`m^{-2\delta}`$ either contains a dyadic or has more than $`m/1000`$ vertices of degree two. This follows from [Theorem B](VARIABLE-EXPANSION-POLES.md) with $`r=m^{2\delta}`$, by choosing $`\delta`$ small enough that its interval has endpoint ratio at least two. Take $`c=\delta/2\lt 1/2`$. We may assume $`K`$ sufficiently large since deleting all edges costs at most $`An`$ by Liu and Montgomery.

In any current block of order $`m>\sqrt K`$ with an edge cut of size less than $`m^{-\delta}`$ times the order of its smaller side, remove the cut edges. Recompute the blocks and repeat while possible. Every block with edges after a split is contained in an old block. Within the split block it is on one side of the cut. These facts follow, for example, because every new 2-connected subgraph is a 2-connected subgraph of the old graph, and old blocks meet in at most one vertex.

For the cost, charge at most $`m^{-\delta}`$ per smaller-side vertex to any incident edge of the block, possibly one just removed. Each edge takes at most two charges at that operation. If it survives with a charge, its new block has order at most $`m/2`$. The charges over the lifetime of each edge therefore sum to $`O(K^{-\delta/2})`$ by a geometric series. The number $`k`$ of deleted edges is $`O(n K^{-\delta/2})`$.

Call the resulting graph $`H'`$. A remaining block of order $`m>\sqrt K`$ has maximum degree at most $`K^c\le m^\delta`$ and vertex expansion at least $`m^{-\delta}/K^c\ge m^{-2\delta}`$. It is 2-connected. Thus the sum $`S`$ of the orders of these $`t`$ large blocks is at most 1000 times their total number of degree-two vertices, counted separately in each block.

* Noncut vertices of degree two in these blocks number at most $`b+2k`$.
* The new forest has at most $`l+2k`$ leaf blocks. For a leaf with no edge loss at any noncut vertex of that leaf, the same block was already a leaf. Indeed its interior still has only the attachment as a possible exit even in $`H`$, and the rest of its component beyond that attachment was already present in $`H`$. Each other leaf charges one distinct lost incidence.
* In any forest the sum of the excesses $`\max\{0,d-2\}`$ is at most the number of leaves. Every cut-vertex node has degree at least two. The total number of cut-vertex incidences at the large blocks is therefore at most $`2t+l+2k`$.

Consequently $`S\le1000(b+l+4k+2t)`$. Since $`t\le S/\sqrt K`$, the last term is absorbed for large $`K`$. Delete all edges in the large blocks at cost at most $`AS=O(b+l+k)`$.

Every remaining block has order at most $`\sqrt K`$. In the new forest put weight one on each cut-vertex node and the number of noncut vertices in a block on its block node. Root the trees arbitrarily. While a tree has total weight greater than $`K`$, choose a deepest node whose current descendant subtree including itself has weight greater than $`K`$. Mark that node and remove its whole descendant subtree from further consideration. Each child subtree has weight at most $`K`$, so deleting just the marked nodes in the end leaves tree parts of weight at most $`K`$. At most $`n/K`$ nodes are marked.

For a marked cut vertex delete all its incident edges, and for a marked block delete all its edges. This costs $`O(\sqrt K)`$ per node by the degree bound and the edge bound for dyadic-free graphs. Noncut vertices in a marked block and marked cut vertices become isolated. Every other surviving connected component is represented within a single remaining tree part, since a path through any deleted node would have to use one of the removed edges. Thus all orders are at most $`K`$. The final cost $`O(n/\sqrt K)`$ fits the claimed bound. $`\square`$

**A consequence for the original question.** A connected dyadic-free graph of minimum degree three with a leaf block of order $`s`$ gives a graph of minimum degree three without a dyadic on at most $`2s`$ vertices. Only the attachment may have degree two in that block. If it does, join two copies at their attachments by a bridge. Hence in a least-order counterexample every leaf block has order at least half the original order and there are at most two for large order. For a bridgeless cubic graph there are no leaf blocks at all, since a cut vertex would need at least four incidences. In either case under the stated degree bound Theorem E gives $`O(nK^{-c})`$ deleted edges for $`1\le K\le n`$. This does not handle an arbitrary degree distribution.
