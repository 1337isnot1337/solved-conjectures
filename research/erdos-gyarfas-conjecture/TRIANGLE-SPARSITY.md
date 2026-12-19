# Triangles with shared vertices in an unrestricted minimum counterexample

**Research note, 12 December 2026, eg19.** Partial structural result for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Written proof under audit. No independent review, formal verification, priority claim or resolution of the conjecture.

[Erdős, 1995, item 3, p. 174](https://revistas.usp.br/resenhasimeusp/en/article/download/74798/78366) asks whether every nonempty finite simple graph of minimum degree at least three has a simple cycle of length $`2^k`$ for some $`k\ge2`$. Call such a length dyadic. Assume a counterexample exists and take $`G`$ of minimum order $`n`$, then minimum size, with no further restriction. Write *cubic* for a vertex of degree three and *high* for one of higher degree.

Every edge has a cubic end, since otherwise we could delete it. No edge is in two triangles, since two such triangles give a square. Thus every triangle consists of three cubic vertices or two cubic vertices and a high vertex. A cubic vertex belongs to at most one triangle.

## The reduction

Write $`U`$ for the cubic vertices on **no** triangle. A *bowtie* here consists of a degree-four vertex and its two incident triangles. Its center has no other neighbors. Its four cubic corners each have one edge outside the bowtie. Form the multigraph $`F`$ on the bowties by drawing an edge for each of these exterior edges between two bowties. There are no loops, as a further edge inside a bowtie gives a square.

**Theorem.** At least one of the following holds.

1. Some vertex of degree at least five lies on at least two triangles.
2. $`\lvert U\rvert\ge2`$.
3. $`\lvert U\rvert=1`$ and some component of $`F`$ is a tree whose exterior edges all go to high vertices or to the vertex in $`U`$.
4. $`U=\varnothing`$ and there are **at least two distinct tree components** of $`F`$ with the following properties. Each has at least three bowties. All edges leaving the component in $`G`$ go to high vertices. Some degree-four vertex outside the component has two neighbors in it. No high vertex outside has more than two neighbors in it, or neighbors in two adjacent bowties of the component.

In particular, the last alternative is considerably more restrictive than the presence of two overlapping triangles. It allows arbitrary degrees at vertices on at most one triangle. The proof also gives a test on the boundary vertices of these trees.

## A quotient allowing shared corners

This construction works even in alternative 1. At each high vertex on triangles choose one of them as its primary triangle. Give each triangle one vertex of $`Q`$. Represent a high vertex on a triangle by its primary triangle, and each vertex on no triangle by a singleton. Each edge outside all triangles becomes an ordinary link between its representatives. For every nonprimary triangle add a virtual link to the primary triangle at its high corner. This link denotes a common vertex and contributes no edge in $`G`$.

The graph $`Q`$ is simple. Two ordinary links between disjoint triangles would give a square, using one internal edge on each side if all ends differ, or two edges on one side if one end repeats. The latter argument also treats a singleton linked twice to a triangle. Two triangles sharing a vertex cannot have an ordinary link between them, since any such link would give a square. Virtual links form disjoint stars and cannot duplicate ordinary links.

The all-cubic triangles and the nonprimary triangles give vertices of degree three. A high vertex of degree $`d`$ on $`s\ge1`$ triangles gives a primary vertex of degree $`2+(d-2s)+(s-1)=d-s+1\ge3`$. Singletons keep their degrees. The order decreases strictly whenever there is a triangle.

For a simple cycle in $`Q`$ with $`r`$ links, $`m`$ of them virtual, record where its two incident links at each visit attach. The ends of a virtual link both name the same high vertex. A visit is active if its two corners differ. Let $`t`$ count these visits. They have a direct path and a detour via the third corner of their triangle. Other visits use their single attachment vertex. Let $`f`$ be $`t`$ minus the number of distinct third corners that do not already occur as attachment vertices on the cycle.

The simple lifts obtained in this way realize exactly the integers in

```math
[r-m+t,\;r-m+2t-f].
```

Indeed the only overlaps between different triangles are at high vertices. Every appearance of a high vertex as an attachment lies at its primary vertex or along a virtual link to that vertex. The appearances therefore form a single consecutive passage, including when two virtual links meet at the primary vertex. Identify those consecutive copies. No other attachment repeats. Each available third corner can be used for exactly one extra edge by choosing one of its visits, independently for distinct third corners. These are all the choices. A virtual link always has an active nonprimary end, and such ends are distinct, so $`m\le t`$.

Write $`a`$ for the number of ordinary links of the cycle between active visits, $`z`$ for the number between two inactive visits, and $`b`$ for the number of virtual links with an inactive end. By counting incidences at the two kinds of visit,

```math
(r-m+2t-f)-2r = a-z-b-f.
```

If $`r`$ is dyadic then the lower end of the lift interval is at most $`2r`$, and neither $`r`$ nor $`2r`$ can occur. Thus $`t\gt m`$ and $`a\lt z+b+f`$.

## Why a tree is forced

From now on exclude alternatives 1 and 2. Then $`G`$ has a triangle. All virtual links correspond to bowties, and both ends are active whenever the link is used. In particular $`b=0`$. The only lost detours come from bowties whose two triangle vertices occur on the cycle without their virtual link. Call such a bowtie *split on the cycle*. Each costs exactly one detour, so their number is $`f`$. Every inactive visit is at a high vertex or a vertex in $`U`$. In particular every link counted by $`z`$ has an end in $`U`$.

Consider a dyadic cycle of $`Q`$ with $`z=0`$. There are more split bowties than ordinary links between active visits. Each split bowtie uses all four of its ordinary links on this cycle, with active visits at its two triangle vertices. On the split bowties take the graph of their ordinary links to one another, retaining multiplicity. For each connected component with $`k`$ bowties, count its internal links and its links to other active visits. These counts over all components sum to at most $`a`$. Since $`a\lt f`$, some component has count less than $`k`$. It has at least $`k-1`$ internal links, so it is a tree with no link to any other active visit.

Consequently this is a whole component of $`F`$, since every bowtie encountered along an ordinary link is active. All its exterior links lead to inactive visits. All four ordinary links at every bowtie in this component occur on the cycle. Say that the cycle *displays* this tree.

Suppose $`U=\varnothing`$. All exterior links of a displayed tree go to high vertices, each used at most twice because the cycle is simple. Deleting the whole tree of bowties from $`G`$ leaves a nonempty graph, since the tree has $`4k-2(k-1)=2k+2`$ exterior edges. It must leave some vertex below degree three. Thus a degree-four vertex outside the tree is used twice.

An outside high vertex $`y`$ cannot see two corners at the same center, by square exclusion. Suppose it sees two bowties joined by a link of the tree. Use the two edges to $`y`$ and that link. In each bowtie the two attachment corners are joined by paths of lengths 1 and 2 if they lie on the same triangle, or 2, 3 and 4 if they lie on different triangles. The paths stay within that bowtie. If either pair lies on different triangles, these choices and the three exterior edges give a simple 8-cycle. Otherwise the three links in $`Q`$ themselves form a triangle, all of whose edges belong to our dyadic simple cycle, which is impossible. Thus a vertex used twice sees nonadjacent bowties. In particular $`k\ge3`$.

## The order available for a degree repair

Let $`h_0,h_1`$ count high vertices on no triangle and on at least one triangle respectively. Write $`p`$ for the number of all-cubic triangles, $`q`$ for the number of other triangles, $`u=\lvert U\rvert`$ and $`N=\lvert V(Q)\rvert`$. Then

```math
n=3p+2q+h_0+h_1+u,\qquad N=p+q+h_0+u,\qquad n-2N=p+h_1-h_0-u.
```

We need $`2N\le n`$ and strict inequality when $`u=0`$ or the unique vertex in $`U`$ has at most one high neighbor.

Every all-cubic triangle sends at most two edges to high vertices. Otherwise the three high vertices would be distinct by square exclusion and deleting the triangle would preserve minimum degree three. For an edge from a high vertex on no triangle to a cubic corner of a mixed triangle, that corner has two high neighbors. These edges are counted by distinct edges of the bipartite subgraph between the two high classes in [Ducoffe–Dumitru, Lemma 3.5](https://arxiv.org/html/2609.28594v1). To recall the argument, join two high vertices when they have a common cubic neighbor with exactly two high neighbors. There is at most one such neighbor per pair. The realizing two-edge paths have private interiors, so any dyadic cycle doubles in $`G`$. The auxiliary graph is therefore 2-degenerate by order minimality.

For $`h=h_0+h_1\ge3`$ the bipartite subgraph has at most $`2h-4`$ edges, by removing vertices of degree at most two until three vertices remain, which span at most two edges. Let $`j`$ count edges from $`U`$ to the first high class. A cubic vertex has at most two high neighbors, since otherwise it could be deleted. Hence

```math
4h_0\le2p+2h-4+j,\qquad j\le 2u,\qquad
n-2N\ge 2-u-\lfloor j/2\rfloor .
```

This suffices. For $`h\le2`$, we have $`q\le2h_1\le4`$ since alternative 1 was excluded. If $`n-2N\le0`$ then $`p\le h_0+u\le3`$ and $`n\le20`$, contrary to [Ducoffe–Dumitru's order bound](https://arxiv.org/abs/2609.28594).

## Finishing the alternatives

Any nonempty graph of order at most $`N`$ obtained below, with minimum degree at least three except possibly for one degree-two vertex, must have a dyadic cycle when twice its order is strictly below $`n`$. Indeed one can join two copies by a bridge at the two defects, if needed. This is the one-defect construction of [Ducoffe–Dumitru](https://arxiv.org/html/2609.28594v1). A cycle cannot use the bridge.

If $`U=\varnothing`$, every dyadic cycle of $`Q`$ displays a tree. There is such a cycle by minimality. Pick a leaf bowtie in one displayed tree. Its single link to another bowtie uses just one of its triangles. The other triangle vertex in $`Q`$ has the partner triangle and two distinct high representatives as neighbors. Both high representatives have degree at least four, since the high vertices in question cannot themselves be bowtie centers. Delete this triangle vertex. Only its partner drops below degree three. By the order bound and the bridge construction the remaining graph still has a dyadic cycle. That cycle must display another component, because it could not use all four ordinary links of the chosen leaf. This proves alternative 4.

Suppose $`U=\{v\}`$. If $`v`$ has at least two high neighbors, their representatives have degree at least four, so deleting $`v`$ from $`Q`$ leaves at most one defect. The new order is $`N-1`$. If $`v`$ has exactly one high neighbor, delete only that link, leaving $`v`$ as the single defect and using $`2N\lt n`$. If $`v`$ has no high neighbor, use $`Q`$ itself. In all cases there is a dyadic cycle with $`z=0`$ in the original quotient, which displays the tree required for alternative 3.

## A stronger obstruction at the boundary of the trees

Assume alternatives 1–3 fail and $`U=\varnothing`$. Let $`\mathcal K`$ consist of **all** components satisfying the conditions in alternative 4. Mark the high vertices on exactly one triangle red. The following test has a universal quantifier over choices inside the trees.

* Omit any one component of $`\mathcal K`$. Choose one bowtie in each remaining component, arbitrarily.
* In each such component keep only the ordinary links between its triangle vertices and the ordinary links to the boundary. Before identifying their outside ends, these links form paths with two boundary ends apiece. Indeed the triangle vertices have ordinary degree two, and a cycle would give a nonempty closed trail in a tree. The two halves of the chosen bowtie are on different paths, by the same argument.
* On the outside high vertices, allow a step from either end of the first of those two paths to either end of the second. Label the step by its component.

**For every choice there is a simple path between two distinct red vertices using no component label twice.** In particular, even after omitting any one tree, the others together must touch at least two distinct vertices that belong to exactly one triangle.

To prove this, identify the two triangle vertices of each chosen bowtie in $`Q`$ and remove the virtual link between them. The two triangle vertices cannot have a common neighbor. A common neighbor within the tree would require parallel tree edges. Outside the tree all links end at high vertices, and two edges to the same high vertex would give a square through the bowtie center. Distinct selected bowties in different components have no edge to one another. Thus these identifications produce a simple graph, and each resulting vertex has degree four.

In the omitted tree delete one triangle vertex at a leaf as in the proof above. The bridge argument again supplies a dyadic cycle of length $`r`$. Count each identified visit as active. Let $`w`$ count identified visits that pass between different triangles of their bowtie and $`i`$ count inactive visits. Each such crossing has internal lengths 2, 3, 4 instead of 1, 2. An identified visit staying on one triangle has the usual lengths 1, 2. No other visit can use any vertex of that bowtie. Thus the interval now starts at $`2r+w-i-m`$ and ends at $`2r+a-f+2w`$, with $`m,a,f`$ defined on the remaining links and visits as above.

If $`a\lt f`$, the split-bowtie count still gives a displayed tree. Indeed every split bowtie still uses all its ordinary links, and an identified neighbor is active. The only deleted triangle vertex had both ordinary neighbors high. Such a tree would be an entire component of $`F`$ meeting all conditions of alternative 4, by the same deletion and 8-cycle arguments. But each such component has either an identified bowtie or the deleted triangle vertex. So $`a\ge f`$, and avoiding $`2r`$ requires

```math
w\gt i+m.
```

Discard each crossing whose component contains any virtual link of the cycle. At most $`m`$ crossings are discarded because there is only one chosen bowtie in a component. Each remaining crossing follows ordinary links in both directions until it reaches the two outside high vertices of a permitted step. This gives more than $`i`$ steps with distinct labels.

In the multigraph of these steps, each endpoint is a high visit of the simple cycle. Its degree is at most two. An active endpoint has degree at most one, since two step incidences would both attach at the high vertex itself. Active endpoints are red. If no path joined two active endpoints, each path component would have at most one active endpoint and each cycle component would have none, even for a loop or a parallel pair. The number of steps would then be at most the number of inactive visits. This contradiction proves the test.

## Limits and related work

The proof takes the auxiliary graph and the one-defect comparison from [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594v1). [Bisch](https://doi.org/10.5281/zenodo.21574476) identifies the degree-four apex of an isolated cubic edge. [MathLab, version 2, Sections 4–5](https://doi.org/10.5281/zenodo.25118064) counts these disjoint triangles and lifts cycles through distinct corners. [Cameron Lyons](https://github.com/Cameron-Lyons/formal-math-lab/blob/8699f07af4bfff18b07f6d4c4f38e73df1ee3e4f/erdos/64-power-of-two-cycles/notes/degree-components.md) proves that every disjoint triangle packing misses at least two cubic vertices. Those vertices can still lie on other triangles.

[Salehi Nowbandegani and coauthors](https://arxiv.org/abs/1109.5398) use triangle expansion for cubic claw-free graphs. [Keerthan](https://isitsolved.com/journal/b396e333efc8) and the [lollipoll archive](https://doi.org/10.5281/zenodo.24642730) use shared corners in claw-free graphs. Here high vertices may have bare edges to other triangles, which allows inactive visits even away from the bowties. [EvanDashRust's mixed replacements](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/reviewer/mixed_poles.md) also treat collisions at identified ports.

The test is necessary only. It does not rule out a system of trees with the stated paths, a vertex of degree at least five on multiple triangles, or graphs with cubic vertices off the triangles. In particular the triangle-free case remains open here.
