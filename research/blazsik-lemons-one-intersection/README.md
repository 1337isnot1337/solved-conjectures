# Blázsik–Lemons one-intersection conjecture

For a finite hypergraph $H$ with edges of size at least two, join two of its edges when they meet in exactly one vertex. Blázsik and Lemons conjecture that if this graph has even chromatic number $k$, then $H$ admits a weak proper $k$-coloring. They proved the cases $k=2,4$. Gyárfás, Riasanovsky and Sherman-Bennett proved the bound for all uniform triple systems when $k\ge2$. The general conjecture remains open here. [Blázsik and Lemons, Conjecture 3.1](https://doi.org/10.1016/j.disc.2025.114810) · [Preprint](https://arxiv.org/abs/2406.12118) · [Uniform triples](https://arxiv.org/abs/1509.00551) · [Issue #842](https://github.com/1337isnot1337/solved-conjectures/issues/842).

## Linear rank for large even palettes

For some absolute constant $`\gamma>0`$ the desired coloring exists for every sufficiently large even $`k`$ when every edge has at most $`\gamma k`$ vertices. This improves the previous condition $`r^{200r}\le k`$ on the rank $`r`$. We count edges through a vertex separately by size and bound the number of colors excluded during two random coloring steps. The degree of a vertex in the full hypergraph can be much larger than any fixed power of $`k`$. The unrestricted problem remains open.

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/blazsik-lemons-one-intersection/LINEAR-RANK.md) · [Weighted estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/blazsik-lemons-one-intersection/COLOR-COST.md) · [Sources and review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/blazsik-lemons-one-intersection/LINEAR-REVIEW.md)

## Independent transversals that partition all vertices

Let $F$ be a hypergraph with no one-point intersections between different edges. Partition its vertices into arbitrary blocks of the same size $b\ge2$. There is a proper weak $b$-coloring of $F$ using every color exactly once in each block. In particular joining all pairs within the blocks to $F$ still gives a $b$-colorable hypergraph. This covers palette gadgets made of mutually disjoint complete graphs of order $b$, coupled by an arbitrary single edge class with no one-point intersections.

First there exists one independent transversal $T$. Add each entire block as a hyperedge. The one-intersection graph is bipartite because original edges form one independent class and the disjoint blocks form another. Coincident edges can be assigned to either class. Blázsik and Lemons' bipartite theorem yields a proper two-coloring (the edgeless-intersection case also follows by greedy coloring). Select one vertex of the first color in each block. This proves existence of $T$ and works for unequal blocks of size at least two as well.

Start with arbitrary bijective colors in the equal blocks. If color $i$ contains an entire edge $e$, choose $v\in e\setminus T$. Swap the color of $v$ with the color $j$ of the member of $T$ in the same block. The two colors differ because each block has one vertex of each color. The color-$`i`$ transversal has gained one member of $T$. Every edge newly monochromatic in color $j$ would contain $v$, and all of its other vertices would previously have color $j$. Its intersection with $e$ is exactly $`\{v\}`$. It cannot equal $e$ since $|e|\ge2$. This contradicts the hypothesis on $F$. Thus no other color acquires a new monochromatic edge.

Continue repairing color $i$ until it is independent. This takes at most one swap per block because the number of its members in $T$ increases at every swap. Repair each remaining bad color in turn. A color once made proper stays proper during every subsequent repair. This partitions all vertices into independent transversals. For even $b$ there is also a short direct proof: pair up the vertices in each block, apply the bipartite theorem to $F$ together with this matching, and refine each of the two colors separately into $b/2$ colors in every block. The swap proof also gives odd block sizes.

A matching containing a pair from every edge of an individual edge class would suffice for the even-$`k`$ conjecture if available for all $k$ classes. The union of those matchings has maximum degree at most $k$ and is $k$-edge-colorable; Brooks' theorem applies since $K_{k+1}$ has odd order and needs $k+1$ edge colors, and an odd cycle cannot be covered by two matchings. The matching condition can already fail for one uniform edge class. Take the seven complements of the lines of the Fano plane. Every pair of complements meets in two points, while each pair of points belongs to just two complements. A matching has at most three pairs, covering at most six of the seven hyperedges. The independent-transversal theorem therefore applies to examples where the matching argument fails.

## December 12 research checkpoint

The [hole exchange argument](hole.md) rules out singleton color classes in every coloring omitting one vertex of a saturated uncolorable example. The [matching theorem](four-parts.md) proves the conjectured color bound whenever the edges of size at least three within each type separately are transversal to a partition into at most four parts. The partitions can vary with the type. Both are partial written results. The unrestricted conjecture remains open. [Finite checks](check_four.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/842)

The source is [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5). The December 12 screen compared the article, the earlier uniform triples result, citation records, arXiv, DataCite, Hexagon, Palomar, GitHub issues and proof repositories, formal library indices, and both branches. It found the published equal-block result here and no resolution of the full question. OpenAlex search was rate-limited. These checks do not establish priority for the partial results. Separate GPT-6.3 Astra passes checked the singleton proof and four-part construction. There was no external review or Lean verification.

## Two arbitrary types and clique reduction

The [two-type extension](two-unrestricted.md) proves the conjecture when all but two types admit matching support. It allows arbitrary edge sizes in those two types. The [projection argument](projection.md) also excludes from any smallest counterexample a set of $k$ vertices whose two-element edges miss at most a matching. Both statements are partial results toward [Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5). The unrestricted problem remains open here.

A [two-vertex color-class exclusion](two-vertices.md) raises the minimum order of a counterexample from $2k+1$ to $3k+1$ for even $k\ge 6$. The proof treats changes of triple type and then the case where a marked color moves only along pairs. [Local and small-graph checks](check_two.py).

[The matroid case](balance.md) proves the conjecture whenever the minimal edges within each type constitute the circuits of a matroid. A minimum counterexample of order $km+1$ would have independence number exactly $m$, while the selection lemma in the proof gives a common independent set of size $m+1$. The proof also covers types that can be replaced by such circuit families, including matchings, if every old edge contains a new circuit. The general case remains open. [Small-state and selection checks](check_balance.py).

## Reconfiguration with one type removed

[The extension lemmas](reconfiguration.md) give a proper coloring if one type becomes pairwise intersecting after deleting at most $`\lfloor(k-2)/2\rfloor`$ of its edges. The other types can be arbitrary. More generally it suffices to give the other types a proper partial coloring with at most $k-2$ colors in which at least one edge of each disjoint pair in the first type sees two different colors. [Small-board checks](check_reconfiguration.py). This leaves the unrestricted even case open.

## Balanced colorings and local obstructions

For even $k$ and at most $3k$ vertices, a hypergraph covered by $k$ types has a proper $k$-coloring with at most three vertices of each color. The [short proof](few-vertices.md) replaces the pairs and triples of each type by a matching and applies an equitable coloring theorem of Kierstead and Kostochka. The implied order bound for a counterexample was already known from the [two-vertex argument](two-vertices.md). [Check](check_few.py).

A counterexample contains, for every $j$ with $1\le j\lt k$, a vertex set that is not $j$-colorable and in which each vertex sees at most $j$ types. For $j=2$ such sets need not come from odd cycles of pairs. The [note on local types](local-types.md) proves this with an eight-vertex example built from the $2$-$(6,3,2)$ design. [Check](check_local.py). Both notes are partial, and the general even case stays open.
