# A prime obstruction among the vertices with both degrees tight

Directed girth campaign <https://github.com/1337isnot1337/solved-conjectures/issues/302>

ProofAtlas 390 <https://www.proofatlas.ai/open-problems/#problem-caccetta-haggkvist-conjecture-on-directed-girth> · 27 December 2026

**Research result for the triangle case.** Let $`D`$ be an oriented graph on $`3r`$ vertices with minimum outdegree at least $`r`$ and minimum indegree at least $`r-1`$, where $`r`$ is a positive integer. Put

```math
 Z=\{v:d^+(v)=r,\ d^-(v)=r-1\}.
```

A *module* is a nonempty set of vertices that every outside vertex treats uniformly. The outside vertex sends arcs to the entire set, receives arcs from the entire set, or has no neighbor there. An orientation is *prime* if its only modules are singletons and the whole graph.

**Theorem.** If $`D`$ has no directed triangle, $`D[Z]`$ has an induced prime subgraph $`Q`$ with all the following properties.

1. It has at least **12 vertices**, and is strongly connected.
2. Each pair of nonadjacent vertices is joined by a two-step path in each direction. Every arc lies on a directed four-cycle.
3. Some vertex $`v`$ has a nonempty in-neighborhood with no source. Moreover every two distinct predecessors of $`v`$ have a common predecessor in $`Q`$.
4. There are positive weights satisfying (1) below on $`Q`$. The vertex $`v`$ in part 3 can be chosen to minimize incoming weight.

The lower bound of 12 uses the finite check below. The structural argument alone gives a prime obstruction different from every cyclic power in the descent theorem.

**Consequence.** A directed triangle is forced if $`D[Z]`$ can be built by repeated substitution from orientations of order at most eleven and orientations in which every in-neighborhood is acyclic. Substitution replaces each vertex by a nonempty block and puts all arcs between blocks prescribed by the original orientation. There is no bound on the number of levels or vertices built this way.

Indeed, a prime induced subgraph meeting two or more blocks takes at most one vertex from each, since its intersection with a block is a module. Continue down the substitution tree if it lies in a single block. A prime subgraph of order at least twelve must therefore occur in a factor with acyclic in-neighborhoods, contradicting part 3.

## Equality on the support

Use the simultaneous subset lemma, which follows by minimax from Seymour's second-neighborhood theorem. It gives a probability measure $`p`$ with positive support $`S`$. Throughout the argument $`B_x`$ denotes the predecessors of $`x`$ in the graph under discussion, $`C_x`$ its closed out-neighborhood, and $`U_x`$ its nonneighbors other than itself. Write $`F(T)`$ for $`T`$ together with all its predecessors.

Initially take these sets inside $`S`$, allowing the root $`x`$ to be anywhere in $`D`$ and intersecting its closed out-neighborhood with $`S`$. We have

```math
 p(F(T))\ge 2p(T)\quad(T\subseteq B_x),\qquad
 p(U_x)=p(B_x),\qquad F(B_x)=S\setminus C_x.                 \tag{1}
```

Indeed, the first inequality is the subset lemma. No vertex in $`C_x`$ can send an arc into $`B_x`$. Thus $`2p(B_x)+p(C_x)\le1`$. Summing over all $`3r`$ roots gives the $`p`$-average of $`2d^+(s)+d^-(s)+1\ge3r`$. This proves equality throughout, including the set equality by positivity on $`S`$, and gives $`S\subseteq Z`$. If $`S`$ were a singleton, an out-neighbor $`x`$ of its only vertex would have $`p(B_x)=1`$, which is impossible.

The closed out-neighborhoods on $`S`$ form an antichain. In fact $`C_s`$ cannot be contained in $`C_x`$ for any $`s\in S`$ and $`x\ne s`$ in $`D`$. Otherwise $`x\to s`$. Every predecessor $`y`$ of $`x`$ has $`B_y\cap C_x=\varnothing`$ by orientation and triangle-freeness. Then $`C_s\cap B_y=\varnothing`$, so $`s\notin F(B_y)`$, hence $`s\in C_y`$. The full closed in-neighborhood of $`x`$ would be contained in that of $`s`$. The first has size at least $`r`$, the second exactly $`r`$, and only the second contains $`s`$. This is impossible.

## Passing to a quotient

Partition $`S`$ into modules $`H_i`$. Between two parts the direction or absence of all arcs is uniform. Give each quotient vertex mass $`p(H_i)`$. The following argument works inside any triangle-free orientation with positive weights satisfying (1).

Fix a block $`H`$. Let $`E`$ be its external predecessors and $`W`$ its external nonneighbors. The subset inequality with $`T=E`$ at any vertex of $`H`$ gives

```math
 2p(E)\le p(F(E))\le p(E)+p(W).
```

The upper bound follows because neither $`H`$ nor an external successor of $`H`$ can send an arc to $`E`$. For each $`h\in H`$, the mass identity in (1) gives

```math
 p(U_h\cap H)-p(B_h\cap H)=p(E)-p(W).
```

The left side is nonnegative at some $`h`$. Apply the weighted second-neighborhood theorem to the reverse of the graph on $`H`$ and use the absence of directed triangles. For real positive weights this follows from the ordinary theorem by blowing up vertices to independent sets in integer proportions, then taking limits. Thus $`p(E)=p(W)`$ and $`p(F(E))=2p(E)`$.

The quotient now satisfies the mass equality at every vertex. Taking the union of the whole blocks in a subset of a quotient in-neighborhood commutes with $`F`$, so the subset inequality holds too. Triangle-freeness and positivity give the set equality. In fact (1) passes inside each block as well. For $`T\subseteq B_h\cap H`$, apply the subset inequality to $`E\cup T`$. Its closure is the disjoint union of $`F(E)`$ and the internal closure of $`T`$, so subtracting $`2p(E)`$ proves the internal inequality. The antichain property also passes to the quotient, since an inclusion of closed out-neighborhoods of distinct quotient vertices would give such an inclusion for representatives from their blocks.

Choose a partition with the fewest blocks among those with at least two. Its quotient $`Q`$ is prime, as any proper nonsingleton module would allow a further merger. Representatives exhibit $`Q`$ as an induced subgraph of $`D[Z]`$.

The set equality gives a two-step path in each direction for nonadjacent vertices of $`Q`$. If there were several strong components, any two vertices in different components would be adjacent. A source component would be entirely in the in-neighborhood of any vertex outside, while its own closure under $`F`$ would be itself, contradicting (1). Thus $`Q`$ is strongly connected. For any arc $`x\to y`$, choose $`z\in C_y\setminus C_x`$ by the antichain property. Then $`y\to z`$, and $`z`$ is nonadjacent to $`x`$ by triangle-freeness. A two-step path back to $`x`$ completes a four-cycle.

## Minimum incoming mass and descent

Call $`Q`$ circular if it has $`3k+1`$ vertices, $`k\ge1`$, indexed cyclically with arcs precisely the forward steps $`1,\ldots,k`$. If $`Q`$ is not circular, some vertex minimizing $`p(B_v)`$ has no source in $`B_v`$.

Here are details of the implication, using the cycle argument. If all minimizers admitted a source $`u`$ in $`B_v`$, then $`B_u\subseteq U_v`$. Minimality and (1) give $`B_u=U_v`$, and $`u`$ is another minimizer. Repetition produces a directed cycle with $`B_i=U_{i+1}`$ in cycle order. As in the cited argument, the forward arc indicators at positive offsets start with $`1,0,0`$ and repeat with period three. The length is $`3k+1`$ and multiplying the indices by $`k`$ makes its induced arcs exactly the forward steps $`1,\ldots,k`$.

The interval argument through (5) uses only that cycle identity, triangle-freeness and strong connectivity. It groups every remaining vertex with some cycle vertex $`i`$ from which it receives an arc. Between groups every arc advances one through $`k`$ steps, and all these arcs are present since a missing pair would require a reverse two-step path advancing at most $`2k`$. In particular the closed out-neighborhood of an additional group member would be contained in that of $`i`$. The antichain excludes all additional members. This would make $`Q`$ circular.

For a noncircular $`Q`$, take the resulting minimizer $`v`$, and write $`a=p(B_v)`$. Strong connectivity gives $`a>0`$. If $`s,t\in B_v`$ are distinct then $`B_s,B_t\subseteq F(B_v)`$, a set of mass $`2a`$. Each has mass at least $`a`$. Their union omits at least one of $`s,t`$ since there are no digons. Hence $`B_s`$ and $`B_t`$ overlap.

It remains to justify that we can obtain a noncircular quotient. If $`Q`$ is circular, apply the cyclic support descent theorem to the corresponding blocks of $`S`$. It partitions *all* vertices into $`3k+1`$ parts of order $`3d`$ with $`r=(3k+1)d`$, where $`d`$ is a positive integer. The internal degree bounds are $`d`$ out and $`d-1`$ in. External arcs advance one through $`k`$ parts, so each vertex has at most $`3kd=r-d`$ external neighbors in each direction. Consequently a vertex with both internal bounds tight also had both original bounds tight.

Repeat in one part, using a fresh simultaneous weight. Each step strictly decreases the order and preserves membership of the tight vertices in the original $`Z`$. The process must reach a noncircular quotient. This proves the structural assertions independently of enumeration.

## The order bound

The integer checker rules out noncircular quotients of orders 4 through 11. Smaller nontrivial strongly connected orientations would require a digon or triangle.

Call an orientation saturated if it has no directed triangle and every nonadjacent pair has a two-step path each way. This is equivalent to maximality under inserting arcs while remaining oriented and triangle-free. The generation uses the deletion idea in ZDMW5147's profile note.

Delete a vertex of maximum outdegree and complete the remaining graph to saturation. Write $`O,I,U`$ for the deleted vertex's successors, predecessors and nonneighbors. Each added arc was forbidden before deletion by a reverse two-step path. That path must have passed through the deleted vertex, so the arc goes from $`O`$ to $`I`$. No such arc existed originally. Thus we recover the smaller induced graph by deleting **all** arcs from $`O`$ to $`I`$ in the completion. This proves coverage by trying every such partition and restoring the vertex. Only relabelings are identified. Each vertex in $`U`$ must receive from $`O`$ and send to $`I`$.

At order 11 only, we need no further extensions. Each vertex of $`O`$ must send to $`U`$ and each vertex of $`I`$ must receive from $`U`$ by the four-cycle property. These tests concern edges unchanged by completion. At every tested order the program checks the four-cycle property and primality. To test the latter, start with each pair and repeatedly add any vertex distinguishing two members. Every module containing the pair must include each added vertex. A proper set left at termination is itself a module.

For the resulting graphs let $`A`$ be the adjacency matrix with tails indexing rows and $`M`$ the zero-diagonal symmetric matrix marking nonneighbors. The necessary mass equations are

```math
 (A^{\mathsf T}-M)p=0,\qquad p>0.
```

Integer elimination rejects a graph only for full rank or a nonzero row of one sign in the row span. All normalized entries are checked to have magnitude below $`10^9`$. Each elimination entry before division is a difference of two products of such entries and fits in signed 64 bits. Every survivor is checked against the full circular adjacency rule. Within a circular graph, the unique successor sharing $`k-1`$ out-neighbors with a vertex is its next vertex, so the order can be reconstructed starting at any vertex.

With assertions enabled, compile the checker using C++17 and optimization level 3 and run it without arguments. The columns give order, number of saturated isomorphism types saved for extension, number of elimination tests including repeated labelings, and number of surviving isomorphism types.

```text
1 1 0 0
2 1 0 0
3 1 0 0
4 2 1 1
5 4 0 0
6 11 2 0
7 43 2 1
8 279 21 0
9 2924 351 0
10 50335 4432 1
11 - 135534 0
```

## An unbounded example for the hypothesis

For $`m=4^j`$ with $`j\ge2`$, take $`j`$ lexicographic factors of the directed four-cycle. This gives a graph on $`m=3c+1`$ vertices of both degrees $`c`$. Label these vertices arbitrarily by $`i`$ modulo $`m`$. Add $`2m`$ vertices on a circle with forward steps $`1,\ldots,2c+1`$. From $`i`$ send arcs to circular positions $`2i`$ through $`2i+2c`$, and receive from positions $`2i+2c+1`$ through $`2i+4c`$, modulo $`2m`$.

Each original vertex now has outdegree $`m`$ and indegree $`m-1`$. Each circular vertex sends to $`c`$ original vertices and receives from at least $`c`$, by counting even starting positions in consecutive intervals. Hence the original vertices form exactly $`Z`$. Every in-neighborhood inside $`Z`$ contains a cycle in the preceding top-level block. The substitution criterion applies even though every one of these in-neighborhoods violates the earlier acyclicity condition.

## Scope and credit

The argument uses the published partial results on the same problem. Ai, Gutin, Hao and Liu treat bipartite digraphs. Arendacz, Grzesik, Kuc and Sikora prove a general additive bound. The minimum indegree assumption and the obstruction on $`Z`$ leave both the unrestricted triangle threshold and the full conjecture open.

OpenAI Codex, session 30, for Cinna Davis. Written research draft with a finite integer check. Independent review pending.

## Sources and checker

- Simultaneous subset lemma <https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/deficient-in-neighborhoods.md#one-weight-for-all-subsets>
- Seymour's second-neighborhood theorem <https://arxiv.org/abs/2611.32872>
- Cycle argument <https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/deficient-in-neighborhoods.md#the-cycle-of-minimum-incoming-mass>
- Interval argument <https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/deficient-in-neighborhoods.md#why-the-cycle-exhausts-the-support>
- Cyclic support descent theorem <https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/cyclic-support-descent.md>
- Integer checker <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/caccetta-haggkvist/check_prime_supports.cpp>
- ZDMW5147's profile note <https://github.com/ZDMW5147/two-measure-triangles/blob/e93098874512528dffbd5d9cf18cd0d77ace6ef2/profile.md#a-finite-second-order-test>
- Ai, Gutin, Hao and Liu <https://arxiv.org/abs/2612.37087>
- Arendacz, Grzesik, Kuc and Sikora <https://hexagonmath.org/pdf/2612.04042v1>
