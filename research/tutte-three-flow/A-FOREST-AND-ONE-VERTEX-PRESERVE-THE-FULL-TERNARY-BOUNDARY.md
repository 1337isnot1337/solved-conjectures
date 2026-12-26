# A forest and one vertex preserve the full ternary boundary of a wide quintic piece

Let $`H`$ be a connected loopless graph, quintic after its $`q\ge1`$ labelled boundary edges are included. Different boundary edges may meet the same vertex. Give the ordinary vertices signs and let $`f`$ count the monochromatic ordinary edges. Let $`\lambda`$ be the minimum size of an ordinary cut with a cycle on each shore, or infinity if none exists. A parallel pair counts as a cycle. Suppose

```math
                  |V(H)|>5q/3,\qquad
                  \lambda>\max(2q,14q+3f-12).
```

Then contracting a single connected set $`K`$ and deleting the resulting loops gives a graph on **at most $`q`$ vertices** with exactly the same supported boundary words. Deleting the contracted vertex leaves a forest. All original boundary edges retain their labels, and replacing the piece this way works for every exterior. A boundary word is supported if assigning its nonzero values in $`\mathbb F_3`$ permits nonzero currents on all ordinary edges with conservation at each vertex. Extension counts can change upon contraction.

In particular, at this cyclic width even pieces below the order threshold have an exact representative on at most $`\lfloor5q/3\rfloor`$ vertices: retain the piece itself. The [sharper order bound](#reducing-the-order-using-only-the-boundary-size) is the larger of $`\lfloor q/2\rfloor`$ and $`\lfloor(q+22)/3\rfloor`$. The width condition depends on the signing only through $`f`$, which can be taken to be the minimum edge bipartization number.

## Separating the boundary incidences

Attach one new leaf per labelled incidence. Start a set $`S`$ with just those leaves. As long as some ordinary vertex outside $`S`$ has at least two edges into $`S`$, add it. Count edges with multiplicities. Write $`j`$ for the number of ordinary vertices added and $`b`$ for the current number of edges from $`S`$ to its complement, including any unabsorbed leaf edges. Each step with $`a\ge2`$ edges into $`S`$ changes $`b`$ by $`5-2a\le1`$, so $`b\le q+j`$.

As long as the enlarged induced graph on $`S`$ stays a forest, every insertion merges at least two of its components. Therefore $`j\le q-1`$ as long as it remains a forest, and a first insertion producing a cycle would have $`j\le q`$, $`b\le2q`$. This first cycle would lie entirely on ordinary vertices. If the remaining vertices contained a cycle, the corresponding internal cut of $`H`$ would have width at most $`b`$, contrary to $`\lambda>2q`$. If the remaining graph is a forest on $`r`$ vertices with $`c`$ components, the degree sum including all its boundary edges gives $`3r+2c=b`$, including when it is empty. This would give $`j+r\le q+2q/3`$. Both possibilities contradict the hypotheses.

At termination $`j\le q-1`$, $`b\le2q-1`$. Every remaining vertex has at most one edge to $`S`$, hence at least four ordinary neighbors counted with multiplicity inside the remaining graph. Each remaining component contains a cycle. If there were two such components, one of them would give an internal cyclic cut of width at most $`b`$. There is consequently one nonempty connected remainder $`K`$, with distinct owners for all $`b`$ of its boundary incidences.

## Why the contraction preserves every word

For any internal cyclic cut of width $`d`$ in $`K`$, take the shore incident with fewer of the $`b`$ boundary edges. This shore still contains a cycle and so does its complement in $`H`$. Its cut in $`H`$ has width at most $`d+\lfloor b/2\rfloor`$. Some wires counted in that upper bound can be original boundary edges, which only decreases the ordinary cut width in $`H`$. The restricted signing of $`K`$ has $`f_K\le f`$ monochromatic ordinary edges. Thus

```math
      d\ge \lambda-\lfloor b/2\rfloor>13b/2+3f_K-5 ,
```

since $`7b+3f-5\le14q+3f-12`$. Every balanced nonzero boundary word extends on $`K`$ by the [distinct-contact extension theorem](A-FULL-THREE-FLOW-BOUNDARY-FROM-CORRECTIONS-AT-SEPARATED-PORTS.md#extension-with-arbitrarily-placed-contacts). The proof also works with the actual, potentially smaller, threshold $`\lambda>13b/2+\lfloor b/2\rfloor+3f_K-5`$ after the forest has been found, or whenever full support on $`K`$ is known directly.

Any orientation on the contraction prescribes a balanced word on $`K`$ through conservation at the contracted vertex. Extending that word restores all original edges. In the other direction, summing conservation over $`K`$ gives a solution on the contraction. This proves equality for each labelled boundary word separately. The $`j`$ ordinary vertices of the absorbed forest and the contracted vertex form the claimed representative.

Each word can be tested on the representative in linear time in $`q`$. First require zero total boundary current. Delete the contracted vertex and root each remaining tree. At each vertex compute the possible values on its parent edge by adding residues of allowed child currents, local prescribed boundary currents and unrestricted nonzero wires to the contracted vertex. Each sum is in the three-element group. Require zero at a root. Conservation at the contracted vertex then follows from the zero total. In particular even a large original piece can have forbidden words caused by the bundled contacts on this retained forest.

## A compulsory internal cut in a minimum graph

Let $`H`$ be any proper connected induced quintic region of a globally vertex-minimum four-edge-connected counterexample. There is no restriction on how its boundary wires meet the region. If $`|V(H)|>5q/3`$, its internal cyclic width satisfies $`\lambda\le14q+3f-12`$, since $`q\ge4`$. Otherwise the contraction above would be a smaller four-edge-connected graph: every cut lifts and $`K`$ contains at least two vertices. A three-flow on that graph would restore a three-flow on the original.

The same cut conclusion holds for a vertex-minimum counterexample among four-edge-connected loopless quintic multigraphs. For a contradiction use the full support on $`K`$ above. Its actual boundary size $`b`$ is at least four by the ambient edge connectivity. Replace $`K`$ by a $`b`$-cycle with doubled edges, putting one original attachment per vertex. Every cut splitting this cycle costs at least four, and every other cut lifts. When $`|K|>b`$ this is a strictly smaller quintic graph and any of its flows lifts. If $`|K|=b`$, every site of $`K`$ is an owner and has ordinary degree four. Its order cannot exceed five unless it has a cyclic cut: for simple graphs of order at least six this follows from Corrádi–Hajnal, and with parallel edges the complementary forest of a parallel pair would have cut size at least $`2(|K|-2)+2`$ against at most four edges leaving that pair. If $`K`$ has a cyclic cut its width is at most $`2b`$, contrary to $`d>13b/2+3f_K-5`$ for $`b\ge4`$. The only remaining possibilities have $`b=4`$ or $`5`$. At $`b=4`$ simplicity is impossible and the same parallel-pair count rules out a forest complement. At $`b=5`$ a single quintic vertex receives all five attachments and gives the strict reduction. [Two disjoint cycles at minimum degree four](https://www.sciencedirect.com/science/article/pii/S0095895602000126).

## Reducing the order using only the boundary size

For any $`q\ge1`$ under the same cyclic width hypothesis, an exact physical boundary representative has order at most

```math
        \max\left(\lfloor q/2\rfloor,\,\lfloor(q+22)/3\rfloor\right).
```

Indeed, if $`H`$ has two disjoint cycles, the shorter has length at most $`|V(H)|/2`$ and ordinary cut width at most three times its length. Thus $`|V(H)|\ge2\lambda/3`$. For $`q\ge2`$ the stipulated width exceeds $`5q/2`$. For $`q=1`$ the loopless fragment necessarily has at least two sites. In either case $`|V(H)|>5q/3`$, so the preceding contraction into a forest and one vertex $`z`$ is available.

Repeatedly merge the ends of any pair of parallel edges and delete loops. This preserves every prescribed word because two nonzero ternary currents can realize each possible transfer. All such pairs use $`z`$ as the ordinary sites outside it still induce a forest. After termination let that forest have $`m`$ sites, $`c`$ components, $`p\le q`$ original ports and $`t`$ edges to $`z`$. Its sites retain quintic degree including all attachments, so $`t+p=3m+2c`$. There is at most one edge from each site to $`z`$, hence $`2m+2c\le p`$. A nonempty forest therefore gives $`m+1\le\lfloor q/2\rfloor`$, while an empty forest leaves one site.

If $`H`$ has no two disjoint cycles, its unchanged order already satisfies $`|V(H)|\le(q+22)/3`$. Such a graph has a set of at most three vertices meeting all cycles by the classical two-cycle transversal theorem. For a loopless multigraph subdivide every edge once, then replace each selected subdivision site by an original endpoint. Each removed original site of degree at most five decreases the cycle rank by at most four. Thus $`H`$ has cycle rank at most twelve. Its cycle rank is $`(3|V(H)|-q)/2+1`$, proving the bound. [Two-cycle transversal theorem](https://www.sciencedirect.com/science/article/pii/S0012365X20301837).

Consequently, in either class of smallest counterexamples above a proper connected induced quintic region with $`q\ge4`$ must have $`|V(H)|\le(q+22)/3`$ or an internal cyclic cut of width at most $`14q+3f-12`$. If the order alternative fails the region contains two disjoint cycles, and high width would force the strict reduction already proved.

## Full support for groups of up to three contacts

Suppose a connected region with full ternary boundary support can be contracted so that deleting the resulting vertex leaves a forest, as in the large-piece theorem. The original piece then extends **every** balanced ternary word whenever its contacts can be partitioned into groups of at most three whose owners in different groups have ordinary distance at least three. Contacts within one group may coincide.

To see this reduce all parallel pairs as above. A remaining tree outside the hub on $`m`$ sites with $`p`$ original contacts has $`2m+2\le p`$ by the per-component degree sum. It cannot use only one group since $`p\le3`$ would give $`m=0`$. If it uses $`k\ge2`$ groups, choose one port owner from each. A closed tour traversing every tree edge twice has length $`2(m-1)`$. It visits these $`k`$ sites at mutual distance at least three, giving $`3k\le2(m-1)`$. But $`2(m-1)\le p-4\le3k-4`$. This contradiction leaves only the hub, on which total balance suffices. All retained tree paths consist of original edges, so the separation is measured before contraction.

The distance bound here cannot be reduced to two for pieces with a full region and a forest complement. Use a hub $`z`$, a vertex $`u`$, and four other sites each joined to both $`u`$ and $`z`$. Add $`uz`$ and put three ports at each of the four sites. Deleting $`z`$ leaves a tree, and the groups of three are pairwise at distance two. Prescribe group sums $`1,1,-1,-1`$ using nonzero port values. At a site of group sum $`a`$, both ordinary wires must carry $`a`$ out of that site, since they are nonzero and sum to $`-a`$ modulo three. At $`u`$ their contributions already sum to zero, forcing zero on $`uz`$. This balanced word is forbidden. A single peripheral obstruction therefore survives even with a full region at the hub.

The [exact verifier](verify_bundled_boundary_forest.py) exercises the closure accounting and compares support word by word on an example with four contacts at a single site. A global finite list of obstructions would require control of regions across the narrow cuts allowed by this theorem.
