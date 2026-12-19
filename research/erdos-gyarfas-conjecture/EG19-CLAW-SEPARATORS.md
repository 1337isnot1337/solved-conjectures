# Small components after deleting a few vertices of a nearly claw-free graph

**Research note, eg19, 12 December 2026.** Written partial result toward [Erdős problem 64](https://www.erdosproblems.com/64), [original question, item 3](https://revistas.usp.br/resenhasimeusp/en/article/download/74798/78366) and [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). No independent review, formal verification or priority claim.

## Statement

Graphs are finite and simple. Say *dyadic* for a power of two at least four. Suppose $`G`$ has $`n>0`$ vertices and no simple cycle of dyadic length. Let $`X`$ be **any** set such that $`F=G-X`$ is claw-free, meaning that no vertex of $`F`$ has three pairwise nonadjacent neighbors there. Put $`x=\lvert X\rvert`$ and let $`b`$ count vertices of $`F`$ of degree below three **in** $`G`$. Degrees in $`G`$ are unrestricted.

There is an absolute $`C\ge1`$ such that for every dyadic $`p\ge32`$ one can remove a set containing $`X`$ of size at most

```math
 14\,000(Cpx+b)+n\left(\frac{1842}{1843}\right)^{p/32}
 \tag{1}
```

and leave components of order at most $`3^p`$. For $`G`$ of minimum order among counterexamples to Erdős–Gyárfás one can take $`C=2`$.

In particular, for any $`K\ge2`$ the number of deletions sufficient for components of order at most $`K`$ is

```math
 O\left(x\log K+b+n K^{-1/150000}\right).
 \tag{2}
```

All implied constants are absolute. The exponents here are deliberately loose. For example one may take $`X`$ to be the vertices of a maximal family of vertex-disjoint induced claws. No assumption is made on the number of edges lost at the deleted vertices.

Two consequences follow.

* If $`x+b=o(n)`$ in a sequence, then for any $`\varepsilon>0`$ one can eventually delete $`\varepsilon n`$ or fewer vertices and leave components of order $`O(1+\varepsilon^{-150000})`$. In particular a family of sufficiently large counterexamples with external vertex expansion bounded below by a fixed positive constant needs **linearly many vertex-disjoint induced claws**. Indeed if $`K\le n/4`$ and fewer than $`n/4`$ sites are deleted, take a union of components of size between $`n/4`$ and $`n/2`$ by adding them one at a time. Its external neighborhood is contained in the deleted set. Take $`K`$ sufficiently large depending on the expansion bound and use (2).
* With $`\bar x=\max(1,x)`$, the pathwidth satisfies

```math
 \mathop{\mathrm{pw}}(G)
 \le O\left(b+\bar x\log(2n/\bar x)+n^{1-1/300000}\right).
 \tag{3}
```

Indeed, use $`K=\max(2,\min(\sqrt n,(n/\bar x)^{150000}))`$. Carry the deleted set in every bag and add one remaining component per bag, using one bag for the deleted set alone if there are no components. Then $`n K^{-1/150000}\le\max(n^{1-1/300000},\bar x)`$ and $`\log K=O(\log(2n/\bar x))`$.

This does not exclude graphs with many disjoint claws or low expansion. The estimate with $`x=0`$ also follows directly from the prior claw-free result and the degree deficit below.

## A deficit in every induced subgraph

In a square-free graph, the graph on any neighborhood consists of disjoint edges and isolated vertices. In a claw-free such graph it has independence number at most two, so the maximum degree of the graph is at most four. A vertex of degree four belongs to two triangles and one of degree three belongs to one triangle.

For any $`U\subseteq V(F)`$ put $`J=F[U]`$ and $`d=\sum_{v\in U}(3-\deg_J v)_+`$. We have

```math
 \lvert U\rvert\le 614 d.
 \tag{4}
```

Indeed, let $`N`$ count **all** triangles in $`J`$. Their corner multiplicity is at most two. At a corner used just once there is at most one edge outside its triangle. Use all such edges between singly used corners as a matching. Each unmatched singly used corner has degree two or has an outside neighbor on no triangle. Such a neighbor has degree at most two and can account for at most two corners. A neighbor belonging to two triangles has no outside edge. Thus at most $`2d`$ corners are unmatched and at most $`d`$ vertices belong to no triangle. If $`N>0`$ the [triangle deficit inequality](TRIANGLE-DEFICIT.md) gives $`10N/1021\lt 2d`$. Now use $`\lvert U\rvert\le3N+d`$ in both cases.

The deficit inequality uses the deletion argument of [bacabyz-codex for the Hobbs problem](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/README.en.md). We use it for regions with incomplete degrees. The subsequent argument uses no local cluster enumeration.

## Controlling the exterior paths

Use $`C`$ such that any dyadic-free graph on $`X`$ has at most $`Cx`$ edges. Such an absolute constant exists by [Liu and Montgomery, Theorem 1.1](https://arxiv.org/abs/2010.15802v2), since the interval of even cycle lengths there contains a dyadic integer at sufficiently high average degree. When $`G`$ is of minimum order among counterexamples and $`x\lt n`$, every such graph is 2-degenerate by minimality. For $`x=n`$ just delete everything.

For each of the lengths four and $`p`$ take a maximal family of paths of that length with distinct ends in $`X`$ and disjoint interiors in $`F`$. Ends may repeat across paths. Use separate families for the two lengths. Each family defines a simple graph on $`X`$ since parallel paths give a dyadic cycle. It is dyadic-free by multiplying cycle lengths on lifting. This is the private path argument from [EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/TerminalPathEntropy.md), also used in [Nostos, Appendix B](https://zenodo.org/records/24635956). Each family has at most $`Cx`$ paths.

Let $`B`$ consist of their internal vertices and the $`b`$ deficient vertices. Set $`W=N_F[B]`$ (closed neighborhood in $`F`$) and $`H=F-W`$. Thus

```math
 \lvert B\rvert\le(p+2)Cx+b,\qquad \lvert W\rvert\le5\lvert B\rvert.
```

Mark the vertices of $`H`$ adjacent to $`X`$ in $`G`$, writing $`A`$ for the set of marks. No distinct marks have a simple path of length two or $`p-2`$ in $`F-B`$. Otherwise append the two edges to $`X`$. A common exterior end gives a dyadic cycle, and otherwise the new path contradicts maximality.

## An interval of forbidden distances

There is no shortest path in $`H`$ between two marks of length $`\ell`$ with

```math
  4p/5\le\ell\le p-2.
 \tag{5}
```

To see this, let $`P=(v_0,\ldots,v_\ell)`$ be such a path. No two marks occur two positions apart. In the two parity classes separately, at most half the positions rounded up are marked. Thus there are at least $`(\ell-1)/2`$ unmarked vertices, all internal.

For each unmarked internal vertex $`v_i`$ choose a third neighbor in $`F`$ besides its two path neighbors. This is possible since $`v_i\notin B`$ and $`v_i`$ has no neighbor in $`X`$. That third neighbor is outside $`B`$ by the definition of $`W`$ and off the path by shortestness in the induced graph $`H`$. The two path neighbors are nonadjacent. Since $`F`$ is claw-free, the third neighbor lies in a triangle with one of the two path edges through $`v_i`$.

This finds at least $`(\ell-1)/4`$ distinct edges of $`P`$ with a two-edge detour in $`F-B`$. For each such edge choose one of the indicated third vertices. They are distinct, for the following reasons.

* A vertex used by adjacent edges would be adjacent to the ends of a two-edge subpath, giving a square.
* A vertex of $`H`$ used by two disjoint edges would shorten the path between their extreme ends.
* A vertex of $`W-B`$ already has a neighbor in $`B`$ and has degree at most four in $`F`$, so cannot be adjacent to the four ends of two disjoint edges of $`P`$.

Consequently one can take **any subset** of these detours. This gives all integer lengths from $`\ell`$ up to at least $`\ell+(\ell-1)/4\ge p-2`$ in $`F-B`$. This proves (5).

Put $`r=p/32`$ and let $`U`$ be the vertices of $`H`$ at distance at most $`r`$ from the marks. No two vertices of $`U`$ are at distance exactly $`7p/8`$ in $`H`$. Their respective nearest marks would have distance between $`13p/16`$ and $`15p/16`$, contrary to (5) since $`p\ge32`$. Thus in any component of $`H[U]`$ all vertices are within distance strictly less than $`7p/8`$ of any fixed vertex of that component, **measured in** $`H`$. Indeed distance changes by at most one along an edge. A ball of radius less than $`p`$ in a graph of maximum degree four has at most $`1+4\sum_{j=0}^{p-2}3^j\le3^p`$ vertices.

## The cost of deleting the rest

Set $`S_{-1}=V(H)`$ and for $`i\ge0`$ put $`S_i=\{v\in V(H):d_H(v,A)>i\}`$, including vertices with no path to a mark. Every vertex of $`S_i`$ has degree at least three in $`G`$ and no edge to $`X`$. Its edges leaving $`S_i`$ reach either $`W`$ or $`S_{i-1}\setminus S_i`$. For $`i>0`$ each vertex of that layer has an edge toward a nearer mark, so it has at most three edges to $`S_i`$. At $`i=0`$ a marked vertex has an edge to $`X`$, but its degree in $`F`$ may still be four. We therefore start the recurrence at $`i=1`$.

By (4), for each $`1\le i\le r`$,

```math
 \lvert S_i\rvert
 \le614\left(3(\lvert S_{i-1}\rvert-\lvert S_i\rvert)
             +4\lvert W\rvert\right).
```

Equivalently the coefficient of $`\lvert S_{i-1}\rvert`$ is $`\rho=1842/1843`$ and that of $`\lvert W\rvert`$ is $`2456(1-\rho)`$. Iterating gives

```math
 \lvert S_r\rvert\le\rho^r n+2456\lvert W\rvert.
```

Deleting $`X\cup W\cup S_r`$ now proves (1), since $`x+2457\cdot5((p+2)Cx+b)\le14\,000(Cpx+b)`$.

For $`K\ge3^{32}`$ take $`p`$ to be the largest power of two at most $`\log_3 K`$. Then $`p>(\log K)/(2\log 3)`$ so $`\rho^{p/32}\le K^{-1/(64\cdot1843\log 3)}\le K^{-1/150000}`$. For smaller $`K`$ delete all vertices, increasing the absolute implied constant. This proves (2).

## Related work and scope

The [short path result for disjoint triples and pairs](EG19-TERMINAL-TRIANGLES.md) uses only bounded path lengths. Here (5) lets the path length scale vary. The set $`X`$ may be any transversal of induced claws, including a set whose deletion leaves many degree-four vertices shared by two triangles.

[EvanDashRust’s fragmentation alternative](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/UnrestrictedSmallSeparators.md) allows arbitrary degrees and gives a bounded two-defect comparison as its other outcome. [Uniformly integrable degrees](https://github.com/EvanDashRust/Conjecture-Killers/blob/38f6ce9485aafb1012ba5abd09d5f89995ef3a4e/Research/Erdos64/work/astra63/integrable_ends.md) concerns edge deletion under extra hypotheses including 2-connectivity. The [windmill result](https://github.com/EvanDashRust/Conjecture-Killers/blob/38f6ce9485aafb1012ba5abd09d5f89995ef3a4e/Research/Erdos64/work/astra63/windmill_girth.md) forces many bounded nontriangle cycles at or below a specified minimum order. The [eg17 width bound](https://github.com/1337isnot1337/solved-conjectures/blob/54d20085739ee59eebb94a20c5d3d0ef7b0baf39/research/erdos-gyarfas-conjecture/EG17-WELL-LINKED.md) and [eg05’s sum over regions](https://github.com/1337isnot1337/solved-conjectures/pull/1987) give much stronger width exponents in their settings. Equations (1) and (2) here bound the cost of breaking up the actual graph at **every** scale in terms of induced claws and deficient vertices. They need neither a degree cap nor 2-connectivity nor a smaller-graph alternative.

The 12 December 2026 overlap screen included GitHub repositories, branches, issues, pull requests and discussions, the current research files for issue 296, Hexagon Math, Zenodo, DataCite, OpenAIRE and arXiv. Queries included claw centers, almost claw-free graphs, geodesics, hyperfiniteness, polynomial separators, fragmentation, treewidth and dyadic cycles. Searches were bounded, with some GitHub code queries rate limited. No priority or resolution of the full problem is asserted.
