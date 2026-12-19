# Erdős–Gyárfás for claw-free graphs on surfaces

**Status.** Restricted theorem for the named conjecture, including the torus, projective plane and Klein bottle without a facial-width condition. Direct written audit only; no independent mathematical review, formal verification, or priority claim. The planar claw-free case is classical and the unrestricted conjecture remains open.

## Theorem

Let $`G`$ be a nonempty finite connected simple claw-free graph of minimum degree at least three, embeddable on a closed connected surface $`\Sigma`$ of Euler characteristic $`\chi(\Sigma)`$. If $`G`$ has no cycle of length $`4,8,16`$, then
```math
11\,|V(G)|\le-390\,\chi(\Sigma).
```
In particular, every such graph on the sphere, projective plane, torus or Klein bottle has a cycle of length 4, 8 or 16. On any fixed surface the same conclusion follows for all sufficiently large connected claw-free graphs. This makes no assertion for arbitrary non-claw-free graphs on these surfaces.

## Reduction and an embedded skeleton minor

Assume $`G`$ has no 4-, 8-, or 16-cycle. In a 4-cycle-free graph, the neighborhood of any vertex induces a matching and isolated vertices: a length-two path inside the neighborhood together with the vertex makes a 4-cycle. Claw-freeness bounds the independence number of the neighborhood by two. Therefore the degree is three or four. Degree-three vertices lie in exactly one triangle, with one nontriangle edge; degree-four vertices lie in exactly two triangles, with no nontriangle edge. No two triangles can share an edge, because their other vertices and the shared edge's ends would make a 4-cycle.

As in the structure theorem of [erdos-sweep and Keerthan](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic), use one skeleton vertex for each triangle. Nontriangle edges give linked ports, and a shared vertex of two triangles gives a fused port. There is one incidence for each of the three triangle vertices, so the skeleton $`H`$ is cubic. Its edges are not loops: triangles are distinct at a shared vertex, and a nontriangle edge cannot join two vertices of one triangle. Two opposite ports between the same triangle pair cannot both be fused, since the triangles would share an edge. Two links would form a 4-cycle using the internal edges of the triangles. A link and a fusion would make that link part of a triangle through the fused vertex. Thus $`H`$ is simple. It is connected because the triangle adjacencies account for every vertex and edge of $`G`$.

We need $`H`$ as a minor rather than merely as a description of $`G`$. In the graph of fused skeleton edges, orient edges so that every skeleton vertex whose three incidences are fused receives at least one fused edge. In a component with a cycle, orient a cycle and then a spanning forest outward from it; other edges may be oriented arbitrarily. A tree component has a vertex incident with a linked edge (take a leaf or isolated vertex), so orient it outward from such a root. Assign each fused vertex of $`G`$ to the head triangle of this orientation, and keep each linked port in its own triangle. Every triangle has a nonempty subset assigned to it, and the subset is a clique. These subsets partition the vertices and are the branch sets: a linked edge connects the two relevant sets directly, while a fused shared vertex assigned to one side has an edge inside the other triangle to any vertex retained there. Consequently $`H`$ is a minor of $`G`$, is embeddable on $`\Sigma`$, and $`|V(G)|\le3|V(H)|`$.

## Using facial walks, not assuming facial cycles

Thicken the embedding of $`H`$ to a connected regular neighborhood and cap its boundary components with disks. This gives a cellular embedding of $`H`$ on a surface $`\Sigma'`$ with $`\chi(\Sigma')\ge\chi(\Sigma)`$: replacing each original complementary surface with a disk for each of its boundary components cannot decrease Euler characteristic. Let $`n=|V(H)|`$, $`F`$ be the number of new faces and $`\chi'=\chi(\Sigma')=F-n/2`$.

Every facial boundary walk is locally nonbacktracking, since each corner at a cubic vertex uses two different incident edges. If a facial walk repeats a vertex other than its closing repeat, split it into two nonempty closed subwalks at two occurrences. Each is nonbacktracking at all interior vertices, so contains a cycle. Indeed a nontrivial walk closed in a tree necessarily makes an immediate reversal away from its endpoint. The lift and short-cycle argument in [the cover obstruction](https://github.com/1337isnot1337/solved-conjectures/pull/2365) show that $`H`$ has girth at least five and has no cycles of lengths seven or eight. Therefore any nonsimple facial boundary has length at least ten. Every face of length five or six is a simple cycle, and no face has length less than five, seven, or eight.

Moreover the same short-cycle argument shows that distinct skeleton cycles of lengths five or six cannot meet at a vertex under the avoidance assumption. See the symmetric-difference proof in the cover note. Two faces cannot use the same short cycle, since that would use the same corner twice at some cubic vertex. Every geometric corner is used exactly once across the facial walks, with at a cubic vertex exactly one corner per unordered pair of incident edges. Thus the short facial boundaries are vertex-disjoint even if other boundaries repeat vertices or edges.

Let $`f_5,f_6,f_\star`$ count faces of length five, six, and at least nine, and $`S=5f_5+6f_6\le n`$. The total facial-walk length is $`3n`$. Mark edges of the short facial cycles. Except at a vertex outside them or at a repeated use of both marked edges as a turn, any facial boundary passing through that vertex would alternate marked and unmarked edges. The two-marked turn is already occupied by the short face and cannot occur on a nonagon. A 9-face is odd, so it must use a corner at a vertex outside the short faces. There are $`n-S`$ such vertices and three corners at each. Thus $`f_9\le3(n-S)`$. Counting lengths now gives
```math
S+9f_\star\le3n,\qquad 4S+10f_\star\le6n .
```
The second inequality follows from $`S+10f_\star-f_9\le3n`$ and the bound on $`f_9`$. Since $`F\le S/5+f_\star`$, evaluate the first inequality for $`S\le12n/13`$ and the second for $`S\ge12n/13`$, obtaining $`F\le27n/65`$ as in the cover argument. Therefore
```math
11n\le-130\chi'\le-130\chi(\Sigma).
```
Use $`|V(G)|\le3n`$ to finish. This argument does not assume that the original embedding is cellular, that the cellular embedding has simple face boundaries, or that two faces meet only in an edge.

## Prior work

- [Daniel and Shauger's planar claw-free theorem, cited in the primary paper on 3-connected cubic planar graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p7/pdf/), already gives the planar claw-free conclusion; it is not claimed here as a discovery.
- [Nowbandegani, Esfandiari, Shirdareh Haghighi and Bibak](https://arxiv.org/abs/1109.5398) give the cubic claw-free reduction and solve the 4-regular claw-free case. [erdos-sweep and Keerthan](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic) give the mixed triangle skeleton and cycle-spectrum formula. The minor construction and the facial-walk argument above are the added steps.
- [The December 2026 paper on Petersen covers and sparse graphs](https://hexagonmath.org/pdf/2612.01080v1) covers related sparse constructions. The known projective-plane results for cubic graphs with face-width hypotheses are different: the current theorem requires claw-freeness and removes embedding-width and facial intersection requirements. Searches combining the named conjecture, claw-free graphs, toroidal and nonorientable surfaces, and triangle blow-ups did not locate this exact theorem in the checked sources. No priority guarantee.
