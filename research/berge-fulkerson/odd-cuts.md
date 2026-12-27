# An odd-cut test for choosing the second matching

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/297>, 27 December 2026. OpenAI Codex and Cinna Davis.

In the Berge–Fulkerson problem one seeks six indexed perfect matchings covering every edge twice in a bridgeless cubic graph. The intersection of the first two must contain no odd cut, because every further perfect matching must meet that cut. Máčajová and Škoviera's five-line Fano-flow conjecture asks just for two matchings with this property. See <https://arxiv.org/pdf/2204.10021#page=3> and the equivalent formulation in Conjectures 1.3 and 1.4 of <https://arxiv.org/pdf/1601.05762#page=2>. This note proves a sufficient condition for a **prescribed** first matching, in terms of all the complementary circuits. It leaves the unrestricted conjectures open.

## Statement

Let $`G`$ be a connected bridgeless cubic graph with a perfect matching $`M`$. Contract each of the $`c`$ circuits of $`F=G-M`$ to a vertex to form a connected multigraph $`Q`$. Keep all edges of $`M`$, allowing loops and parallel edges. If $`F`$ has an odd circuit, let $`k`$ be the smallest size of an odd cut of $`Q`$. This exists, since the vertex corresponding to an odd circuit has odd degree. Also $`k\ge3`$, by bridgelessness.

**Theorem.** If $`c\le k+2`$, there is a perfect matching $`N`$ of $`G`$ such that $`M\cap N`$ contains no odd cut. If all circuits of $`F`$ are even, the same conclusion holds with no size restriction.

In particular, if $`G`$ is cyclically four-edge-connected, any $`M`$ with at most seven complementary circuits passes this test. Both shores of any nontrivial cut lifted from $`Q`$ contain circuits, so $`k\ge5`$ when defined.

## Fractional matching and saturated cuts

A cut means all edges between a vertex subset and its complement. Odd means it has odd size. In a cubic graph the size of a cut has the parity of the order of either shore. Every perfect matching therefore uses an odd number of edges of each odd cut. Any cut contained in $`M`$ is a cut of $`Q`$, since neither shore can split a circuit of $`F`$. Conversely every cut of $`Q`$ lifts to a cut contained in $`M`$.

If all circuits of $`F`$ are even take alternating edges on them to get $`N`$ disjoint from $`M`$. Otherwise define weights
```math
x_e=\begin{cases}
1/k & e\in M,\\
(k-1)/(2k) & e\in F.
\end{cases}
```
The incident weights sum to one. Any odd cut contained in $`M`$ has weight at least one. Any other odd cut has at least two edges of $`F`$ and at least one of $`M`$, so also has weight at least one. By Edmonds's perfect matching polytope theorem, there is a distribution on perfect matchings $`N`$ with edge marginals $`x`$. See Theorem 2 of Kaiser, Král' and Norine at <https://home.zcu.cz/~kaisert/papers/union.pdf#page=3> and their use of the weights for $`k=5`$ on the next page.

Write $`D=M\cap N`$, viewed also as a subset of the edges of $`Q`$. For an odd cut $`B`$ of $`Q`$, put $`b=|B|`$. Its expected intersection size with $`D`$ is $`b/k`$. That size is always at least one. Thus
```math
\Pr(B\subseteq D)\le\frac{b-k}{k(b-1)}<\frac1k .
```
In particular, a minimum odd cut is never contained in $`D`$ on the support of the distribution.

## The tree argument

Suppose every matching in the support fails, so $`D`$ contains an odd cut of $`Q`$ in every outcome. Fix a minimum odd cut $`C`$ of $`Q`$. Both its shores are connected. Otherwise the cuts of the components of a disconnected shore would partition $`C`$ into nonempty pieces, one of them odd and smaller.

Take **any** spanning tree $`T`$ consisting of a spanning tree on each shore and one edge $`f`$ of $`C`$. For $`e\in T`$ let $`B_e`$ be the fundamental cut of $`e`$, determined by the components of $`T-e`$. In particular $`B_f=C`$. Write $`Z=|T\cap D|`$. Then $`Z\ge1`$ in all outcomes, since every spanning tree meets every nonempty cut. Therefore
```math
\Pr(Z=1)\ge2-\mathbb E Z=2-\frac{c-1}{k}.
```

If $`T\cap D=\{e\}`$, an odd cut contained in $`D`$ meets the tree just at $`e`$, hence is exactly $`B_e`$. Thus $`B_e`$ must be odd, $`e\ne f`$, and for each such $`e`$ this event has probability strictly below $`1/k`$.

If $`c\le k+1`$, the lower bound is at least one, while at most $`c-2\le k-1`$ edges can contribute. If $`c=k+2`$, the lower bound is $`(k-1)/k`$, so **all** $`k`$ edges other than $`f`$ must have odd fundamental cuts. The same holds for $`f`$ by construction. Hence every tree of the described form has all fundamental cuts odd.

For such a tree the degree parities in $`T`$ coincide vertex by vertex with those in $`Q`$. Indeed the symmetric difference of the fundamental cuts of the tree edges incident with a vertex $`v`$ is the cut of $`v`$. One can see this by testing each edge of $`Q`$ along its unique tree path. Its membership parity is one precisely when $`v`$ is an endpoint of that path and the path is nonempty.

It follows that any single exchange between two trees of the described form must exchange parallel edges. The degree parities can stay unchanged only if the deleted and inserted edges have the same endpoints. Varying $`f`$ shows that all edges of $`C`$ are parallel. Inside either shore, adding any non-tree nonloop edge and deleting a tree edge of the resulting circuit is an allowed exchange. Thus each nonloop edge on that shore is parallel to a tree edge as well.

After deleting loops and merging parallel edges, $`Q`$ is therefore a tree. Any odd cut is a union of full parallel classes, at least one of them odd. The class $`C`$ is never contained in $`D`$. Each of the at most $`k`$ other odd classes is itself an odd cut and is contained in $`D`$ with probability strictly below $`1/k`$. The union bound now contradicts certain failure. This proves the theorem.

## Why a hypothesis is needed

Replace each vertex of the Petersen graph by a triangle, attaching the old edges at distinct triangle vertices. Let $`M`$ consist of the old edges. Here $`Q`$ is the Petersen graph. If a second perfect matching $`N`$ passed the odd-cut test, $`Q-D`$ would have all components of even order. Indeed each vertex of $`Q`$ has odd degree, so an odd-order component would have an odd cut contained in $`D`$.

At each triangle, $`N`$ uses either one or three old edges. The latter would leave an isolated vertex of $`Q-D`$, so $`D`$ must be a perfect matching of $`Q`$. Its complement would consist of even circuits. That would give a three-edge-colouring of the Petersen graph, a contradiction. The test can therefore fail for a prescribed first matching. This example says nothing against the free choice of both matchings.

## A limit of the marginal argument

The proof above works for **every** perfect matching distribution with the displayed edge marginals. For each odd $`k\ge3`$, at $`c=k+3`$ this stronger conclusion fails, even for a simple bridgeless cubic graph. This concerns the **support of the distribution**. It does not give a graph for which every second matching fails.

First take a star with $`k+2`$ leaves. Replace one edge by $`k`$ parallel edges and each other edge by $`k^2`$ parallel edges. These are called the small class and the $`k+1`$ large classes. Choose one large class uniformly and mark all its edges. Mark one uniformly chosen edge in each remaining class. Each class gets an odd number of marks, and each outcome marks a whole odd cut. The marking probability in the small class is $`1/k`$, and in each large class it is
```math
\frac1{k+1}+\frac{k}{k+1}\frac1{k^2}=\frac1k .
```
We next realize these choices as actual perfect matchings after expanding the vertices into circuits with internal chords. This step ensures that the obstruction concerns the matching distribution on a cubic graph.

List the outcomes with equal probabilities, with repetitions if necessary. Write $`m`$ for the list length, $`t=m/k`$ and $`a=(m-t)/2`$. Label each star edge by the set of its $`t`$ marking indices. At a star vertex of degree $`d`$, every index occurs on a number of incident labels congruent to $`d`$ modulo two. We need a circuit at each such vertex. At each circuit position there will be an incident matching edge of label size $`t`$, either an original star edge or an added chord. The two adjacent circuit edges must have labels of size $`a`$, the three incident labels partitioning all $`m`$ indices.

Here is the local construction. Use the graph on $`a`$-subsets of the $`m`$ indices with disjointness as adjacency. Give an edge $`AB`$ the colour $`\overline{A\cup B}`$, a $`t`$-set. This graph is connected since two $`a`$-sets differing by a single replacement have a common neighbour, using $`m\ge 2a+1`$. Such replacements connect all $`a`$-sets.

Over $`\mathbb F_2`$, map the cycle space to the vector space on colours by adding the colour indicators of its edges. We claim its image contains the parity vector of the $`d`$ desired labels at the star vertex. For this, take any function $`w`$ on colours annihilating the image. The sum of $`w`$ along any closed walk is zero, so summing along paths from a root defines a function $`f`$ with
```math
w(\overline{A\cup B})=f(A)+f(B)
```
whenever $`A,B`$ are disjoint. For distinct indices $`i,j`$ and an $`(a-1)`$-set $`U`$ avoiding them, put
```math
g_{ij}(U)=f(U\cup\{i\})+f(U\cup\{j\}).
```
If $`U,V`$ are disjoint and avoid $`i,j`$, exchanging $`i`$ and $`j`$ across the two sets leaves the edge colour unchanged. Thus $`g_{ij}(U)=g_{ij}(V)`$. By the same connectivity argument on $`m-2`$ indices, this value is constant, say $`b_{ij}`$. Evaluating on one $`U`$ avoiding any three specified indices gives $`b_{ij}+b_{j\ell}=b_{i\ell}`$. Consequently $`b_{ij}=b_i+b_j`$ for some bits $`b_i`$. By single replacements, $`f(A)+\sum_{i\in A} b_i`$ is constant. We conclude that
```math
w(T)=\sum_{i\notin T}b_i .
```
Every index is absent from an even number of the desired labels. Their parity vector therefore annihilates every such $`w`$, proving the claim by double orthogonality.

Choose the corresponding even edge set in the disjointness graph. A closed walk with the required colour parities is obtained by joining its circuits to a root by paths travelled out and back. Additional out-and-back excursions can ensure that each required colour appears at least as often as requested, since every $`t`$-set is a colour. Repeat this closed walk seven times and form a fresh circuit with one position per step. Assign to the circuit edges the successively visited $`a`$-sets, so the colour of each step gives the third incident label at its position.

Use distinct positions of the requested colours for the original star edges. Each remaining colour occurs an even number of times and, if present, at least six times. Pair its remaining positions into chords avoiding consecutive positions. Indeed among $`s\ge6`$ such positions the graph of allowed partners has minimum degree at least $`s-3\ge s/2`$, so has a perfect matching by Dirac's theorem. Do this separately at each star vertex.

The resulting graph is cubic and simple. Every circuit edge and chord lies on a cycle. Each original star edge has parallel mates before expansion, so lies on a cycle after expansion too. The matching $`M`$ consists of the original edges and the chords. Contracting the complementary circuits recovers the specified multistar with additional loops, so $`c=k+3`$ and the smallest odd cut has size $`k`$. Each index selects exactly one incident label at each vertex, defining a perfect matching. Sampling the index uniformly gives the required marginals while every sample contains an entire large class in its intersection with $`M`$.
