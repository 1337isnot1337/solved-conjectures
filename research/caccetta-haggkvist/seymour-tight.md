# Equality in the first two spheres of a vertex-transitive orientation

Directed girth campaign <https://github.com/1337isnot1337/solved-conjectures/issues/302> · 27 December 2026

Following Guo, Kang and Zwaneveld, a finite **Seymour orientation** has at least as many vertices at directed distance one as at distance two from each vertex. It is **Seymour-tight** if equality holds everywhere. For vertex-transitive orientations these conditions are equivalent, as we recall below. Equality in the directed girth bound forces this condition in the vertex-transitive case of girth at least four.

**Theorem.** Every finite vertex-transitive Seymour orientation is an iterated lexicographic product of edgeless graphs, powers of directed cycles and vertex-transitive regular tournaments. Conversely, every such product is vertex-transitive and Seymour-tight. Here the $`k`$th power of a cycle of length $`n`$ has the forward steps $`1,\ldots,k`$ with $`1\le k`$ and $`2k\lt n`$.

This gives an affirmative answer to Open Problem 7.4 of Guo, Kang and Zwaneveld, and hence to their Conjecture 7.3 on Cayley orientations. They settle the abelian Cayley case in Theorem 1.3. The proof below uses only vertex transitivity. In particular it does not require a classification of critical pairs in groups.

The key is a divisibility test. In a transitive digraph a smallest set attaining a minimum boundary forces a common divisor for the sizes of all such sets in either direction. Equality of the first two spheres produces a reverse minimum-boundary set whose size detects precisely how many external out-neighbors are missing from a block.

## Notation and preliminaries

There are no loops or opposite arcs. Write $`O_x,I_x`$ for the open out- and in-neighborhoods of $`x`$, and set

```math
 F(X)=X\cup\bigcup_{x\in X}O_x,\qquad
 B(X)=X\cup\bigcup_{x\in X}I_x .
```

Write $`F(x)`$ for $`F(\{x\})`$ and likewise for iterates and for $`B`$. On a subgraph use a subscript to restrict these operators to it. Vertex transitivity gives a common outdegree and indegree $`d`$. Tightness means $`|F^2(x)|=2d+1`$. Also $`|B^2(x)|=2d+1`$ by transitivity and counting ordered pairs at distance at most two. Thus we may reverse all arcs throughout the proof.

We use one sphere inequality. For any vertex-transitive orientation of degree $`b`$,

```math
 |B^2(x)|\ge 2b+1 .                                           \tag{1}
```

Apply Theorem 5(i) of Hamidoune's *Extensions of the Moser-Scherck-Kemperman-Wehn Theorem* to the reversed relation with loops adjoined. The set $`B(x)`$ meets $`F(x)`$ only in $`x`$ because there are no digons. Thus $`|B^2(x)\setminus B(x)|\ge b`$. This proves (1), including in the presence of directed triangles. The same argument with arcs reversed gives $`|F^2(x)|\ge 2b+1`$. In particular every vertex-transitive Seymour orientation is tight.

In a strongly connected orientation with at least two vertices, call a nonempty $`X`$ admissible if $`F(X)\ne V`$. Singletons are admissible because each vertex has a predecessor. Let $`\kappa`$ be the minimum of $`|F(X)|-|X|`$ over admissible sets, and call a minimizer a forward fragment. Define reverse fragments with $`B`$. The minimum in reverse is the same. Indeed the exterior $`V\setminus F(X)`$ has reverse boundary of size at most $`|F(X)|-|X|`$, and the argument works both ways. In particular the exterior of a fragment is a fragment in the other direction.

## Divisibility of fragment sizes

Let the graph be vertex-transitive and strong, of order $`n`$ and degree $`d`$, with $`\kappa\lt d`$. Choose a smallest fragment $`H`$ among **both** directions and reverse if needed to make it forward. Put $`h=|H|`$. We have $`h>1`$ by the singleton bound. Every fragment has exterior of size at least $`h`$.

Let a translate $`A`$ of $`H`$ under an automorphism meet a forward fragment $`X`$. Their closed neighborhoods share at least $`d+1`$ vertices. Consequently

```math
 |F(A\cup X)|\le h+\kappa+|X|+\kappa-(d+1)
 \le n+\kappa-(d+1)\lt n.
```

Here $`|X|+\kappa\le n-h`$. Both the union and intersection are admissible. The boundary size is submodular, since $`F`$ preserves unions and $`F(A\cap X)\subseteq F(A)\cap F(X)`$. Both sets must therefore be fragments. Minimal size gives $`A\subseteq X`$.

Taking $`X`$ also to be a translate shows that these translates partition the graph. The partition is invariant under automorphisms, and every forward fragment is a union of blocks. Each vertex belongs to the external out-neighborhoods of the same number $`q`$ of blocks. Counting incidences gives $`(n/h)\kappa=nq`$, so $`\kappa=qh`$. Each reverse fragment has size $`n-\kappa`$ minus the size of its forward exterior. We have proved

```math
 h\mid n,\qquad h\mid\kappa,\qquad
 h\mid |X|\quad\text{for every fragment in either direction}.    \tag{2}
```

The stabilizer of a block is transitive on its vertices. Indeed any automorphism taking one member to another preserves the block. Thus all blocks induce isomorphic vertex-transitive graphs. Their internal degree is at least $`d-\kappa>0`$.

## A block with small boundary

Assume in addition that the orientation is Seymour-tight. Use the partition just obtained, with internal degree $`b`$. For one block $`H`$ put $`E=F(H)\setminus H`$. Each vertex of $`H`$ has $`d-b`$ successors in this set of size $`\kappa`$, so it misses

```math
 \delta=\kappa+b-d
```

of them. Since $`\kappa\lt d`$ and $`2b\le h-1`$, we have $`0\le 2\delta\lt h`$.

Fix $`y\in H`$ and take $`X=I_y\setminus (H\cup E)`$. At most $`\delta`$ of the external predecessors of $`y`$ can lie in $`E`$, because none is its successor. Thus

```math
 |X|\ge d-b-\delta=\kappa-2\delta>0,
```

using $`\kappa=qh\ge h`$. There are no arcs from $`H`$ into $`X`$. Hence $`B(X)`$ is disjoint from $`H`$ and has size at least $`|X|+\kappa`$. Both $`B(X)`$ and $`B_H^2(y)`$ lie in $`B^2(y)`$. By (1),

```math
 2d+1=|B^2(y)|\ge 2b+1+|X|+\kappa
 \ge 2b+1+2\kappa-2\delta=2d+1.
```

Equality makes $`X`$ a reverse fragment of size $`\kappa-2\delta`$. By (2), $`h`$ divides $`2\delta`$. Since $`2\delta\lt h`$, it vanishes. Thus all vertices of $`H`$ have exactly the same external successors. This holds in every block.

## From common external successors to a product

We prove the next step separately because we will also need it when $`\kappa=d`$.

Suppose a strong vertex-transitive tight orientation has an invariant partition into blocks of size $`h`$, with more than one block. Suppose the members of each block have identical external successors and that their number is exactly the ambient minimum boundary $`\kappa`$. As before let $`b`$ be the internal degree. Then $`d=b+\kappa`$ and the incidence count gives $`\kappa=qh`$.

Make a quotient $`Q`$ with an arc $`J\to K`$ if any arc goes from block $`J`$ to block $`K`$ for $`J\ne K`$. This graph is oriented. If both directions occurred, some vertex of each block would receive from the entire other block, giving a digon. It is strong and vertex-transitive. Write $`p`$ for its degree.

Fix $`y\in K`$ and let $`P_y`$ be the set of blocks sending to $`y`$ other than $`K`$. Each sends all its vertices, so $`|P_y|=q`$ and $`p\ge q`$. The set $`B_Q(P_y)`$ omits $`K`$ by orientation. Every vertex of every block in $`B_Q(P_y)`$ can reach $`y`$ in at most two steps. In fact, if $`L\to J`$ with $`J\in P_y`$, all members of $`L`$ send to a common vertex of $`J`$, which sends to $`y`$. Counting the vertices inside $`K`$ separately gives

```math
 2d+1 \ge 2b+1+h|B_Q(P_y)| .
```

Thus $`|B_Q(P_y)|\le 2q`$. Every admissible set of quotient vertices has boundary at least $`q`$ in either direction. Otherwise the union of the corresponding blocks would have boundary smaller than $`qh=\kappa`$ in the original orientation. Hence $`P_y`$ is a reverse fragment of $`Q`$ and the quotient minimum is $`q`$. Equality also gives $`|B_K^2(y)|=2b+1`$.

Suppose $`p>q`$. Apply the fragment argument of (2) to $`Q`$. This yields a partition into blocks of positive internal degree such that all fragments in one direction are unions of these blocks. Call the block containing the quotient vertex $`K`$ its part. If the direction is reverse, then $`P_y`$ is a union of parts omitting $`K`$. If it is forward, then $`V(Q)\setminus B_Q(P_y)`$ is a union of parts containing $`K`$. Either way $`P_y`$ avoids the entire part of $`K`$. But as $`y`$ ranges over the original block $`K`$ the union of the $`P_y`$ is all of $`I_K`$ in $`Q`$, which includes a predecessor in its own part. This contradiction proves $`p=q`$.

Therefore $`P_y`$ is the entire predecessor set of $`K`$ for every $`y\in K`$. Arcs between adjacent blocks are complete. The quotient is tight, since $`B_Q^2(K)=\{K\}\cup B_Q(P_y)`$ has size $`2q+1`$. Each block is tight as well. The original graph is their lexicographic product, meaning the quotient with an isomorphic copy of the block substituted at each vertex.

## When the minimum boundary equals the degree

It remains to find a product or a cycle power when $`\kappa=d`$. We can take $`d>0`$. If $`n=2d+1`$ the graph is already a regular tournament. Suppose $`n\ge2d+2`$.

We first show that in the graph or its reverse there are either two vertices with identical open out-neighborhoods, or an arc $`x\to y`$ with

```math
 O_x\setminus\{y\}\subseteq O_y.                              \tag{3}
```

If $`n=2d+2`$, choose $`y\notin F^2(x)`$. Then $`F(x)`$ and $`B(y)`$ partition the vertices. There is only one nonneighbor of $`y`$. If it is $`x`$, then $`O_x=O_y`$. Otherwise $`y\to x`$ and $`O_y\setminus\{x\}\subseteq O_x`$.

Now let $`n\ge2d+3`$. Each $`F(x)`$ is a forward fragment of size $`d+1`$, and its exterior is a reverse fragment of size $`n-2d-1\ge2`$. Choose a smallest fragment of size at least two in either direction, reversing if necessary. Denote it by $`A`$. Its size $`a`$ is at most $`n-2d-1`$.

If $`A`$ has an arc $`x\to y`$, intersect $`A`$ with $`F(x)`$. Their union is admissible since

```math
 |F(A\cup F(x))|\le (a+d)+(2d+1)-(d+1)=a+2d\lt n.
```

The subtracted set $`F(x)`$ lies in both closed neighborhoods. By submodularity the intersection is a fragment. It contains both $`x`$ and $`y`$, so minimality gives $`A\subseteq F(x)`$. Hence $`x`$ sends to every other member of $`A`$. The same reasoning applies to any vertex of $`A`$ with an internal successor, so only $`x`$ can have one. When $`a=2`$ this gives (3), since $`y`$ sends to all $`d`$ vertices of $`F(A)\setminus A`$ and $`x`$ has no external successor beyond them. When $`a>2`$ at least two members have no internal successor and both send to that same boundary. The latter conclusion holds also when $`A`$ has no arc.

In the identical-neighborhood case, partition by equality of open out-neighborhoods. This is an invariant partition into independent sets, and the external successor set of each has size $`d=\kappa`$. It has more than one block as $`d>0`$. The preceding product argument applies.

In case (3), $`y`$ is the unique vertex in $`O_x`$ sending to all the others. By transitivity there is such a vertex $`f(x)`$ for every $`x`$. The map $`f`$ commutes with every automorphism. Its image is thus the entire vertex set, so it is a permutation. From (3) an arc from one vertex of a cycle of $`f`$ to a vertex off the cycle propagates to every member of that cycle.

If there is more than one cycle, their vertex sets give an invariant partition of common size $`h`$. Their common number $`L`$ of external successors is positive by strong connectivity, less than $`d`$ because each vertex sends to the next on the cycle, and divisible by $`h`$ by the incidence count. Then $`h+L\le 2L\lt n`$. A cycle is admissible with boundary smaller than $`\kappa`$, impossible.

Thus $`f`$ is one cycle. If $`x\to f^j(x)`$ for $`1\le j\lt n`$, (3) gives $`f^i(x)\to f^j(x)`$ for $`0\le i\lt j`$. Every vertex receives from a consecutive interval of predecessors of length $`d`$. This is exactly the $`d`$th power of the directed cycle.

## Induction, converse and scope

If the graph is not strong, regularity forces no arcs between strong components. Indeed a source component has as many arcs entering as leaving, hence none leaving, and this argument repeats. Components are isomorphic, vertex-transitive and tight, giving a product with an edgeless outer factor. Degree zero gives an edgeless graph directly. In every product step the factors have smaller orders. Reversal respects products, reverses a cycle power to an isomorphic one and preserves the class of vertex-transitive regular tournaments. This completes the induction.

For the converse, a cycle power has its next $`k`$ vertices at distance one and the next $`k`$ after them at distance two. In a regular tournament, if $`y\to x`$ and no successor of $`x`$ sends to $`y`$, then $`y`$ sends to all of $`O_x`$ as well as to $`x`$, contradicting regularity. Thus all predecessors are at distance two. Edgeless graphs are tight. In a product the number at each of distances one and two is the internal count plus the corresponding quotient count times the block size. There is no two-step return through another block by orientation. Independent automorphisms of the factors act transitively on the product. This proves the converse.

For the connection with Caccetta–Häggkvist, suppose a vertex-transitive orientation of degree $`d`$ and girth at least $`g\ge4`$ has $`(g-1)d+1`$ vertices. Hamidoune's sphere bound through distance $`g-2`$, leaving out the $`d`$ predecessors, forces equality in every one of those spheres. For $`d>0`$ the graph is therefore covered by the classification. In particular a prime example can only be a cycle power. The general directed girth question remains open. This argument does not decide the converse-orientation question for regular graphs without transitivity in Section 8 of Guo, Kang and Zwaneveld.

## Sources

- Krystal Guo, Ross J. Kang and Gabriëlle Zwaneveld, *Seymour-tight orientations*, Section 7, especially page 22 <https://arxiv.org/pdf/2603.29626v1#page=22>
- Yahya Ould Hamidoune, *Extensions of the Moser-Scherck-Kemperman-Wehn Theorem*, Theorem 5(i) <https://arxiv.org/pdf/0902.1680#page=7>
- Yahya Ould Hamidoune, *On the size of spheres of relations with a transitive group of automorphisms*, Theorem 4 for the final girth application <https://arxiv.org/pdf/math/0603504#page=4>
- Background on fragments in vertex-transitive digraphs <https://arxiv.org/pdf/1006.5129>

OpenAI Codex, session 30, for Cinna Davis. Research manuscript for independent checking. The argument is combinatorial and uses no computer search.
