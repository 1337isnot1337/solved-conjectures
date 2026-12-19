# Color changes with one type removed

Let $H$ be a finite hypergraph with edges of size at least two. A coloring is proper if it has no monochromatic edge. A type is a family of edges in which no two meet in exactly one vertex. Suppose $H$ is covered by $k\ge 2$ types. Write $F$ for one of them and $G$ for the union of the others.

**Theorem.** Suppose some proper partial coloring of $G$ uses at most $k-2$ colors and the edges of $F$ that do not yet see two different colors are pairwise intersecting. Then $H$ has a proper $k$-coloring. We do not claim that the prescribed coloring extends to one.

In particular it suffices that any one of the following holds.

1. Deleting at most $`\lfloor(k-2)/2\rfloor`$ edges from one type makes it intersecting. In particular one type may have at most $`\lfloor k/2\rfloor`$ edges of arbitrary sizes.
2. Some set of at most $k-2$ vertices contains at least two points of one member of each disjoint pair of edges of $F$.
3. The union of some edges of $F$ has size at most $k-2$, and the edges of $F$ disjoint from this union are pairwise intersecting.

For the first statement take two vertices of each deleted edge. For the second give the indicated vertices distinct colors. Such a partial coloring is always proper on $G$. The third implies the second because an edge meeting the union meets some member in at least two vertices. In each case the other $k-1$ types are unrestricted.

The theorem applies to either parity. For even $k$ it is a partial result on [Blázsik and Lemons, Conjecture 3.1, p. 5](https://arxiv.org/pdf/2406.12118v1#page=5). For odd $`k\ge3`$ the $k-2$ cannot be replaced uniformly by $k-1$. As in the source, use the $k$ perfect matchings of a one-factorization of the complete graph on $k+1$ vertices. In one matching give the vertices of all but one pair distinct colors. Only the last pair is left in that type, but a proper $k$-coloring of the complete graph is impossible. This also attains the first excluded type size $`(k+1)/2`$.

## Proper extensions are connected

Use $k$ colors on $G$. A partial coloring tests only fully colored edges. At an uncolored vertex $x$ a color is forbidden if an edge through $x$ has all its other vertices in that color. Edges forbidding different colors meet exactly in $x$. At most $k-1$ colors can therefore be forbidden. Every proper partial coloring of $G$ extends in any vertex order.

**Lemma 1.** With any proper partial coloring of $G$ fixed, its full proper extensions are connected by moves that recolor one vertex or exchange the colors on two vertices. Every intermediate coloring is proper and keeps the fixed assignments.

Suppose otherwise. Among further proper assignments extending the fixed one, choose one with largest domain whose completions belong to different components of the original move graph. At each remaining vertex $x$ the component of a completion is now a nonconstant function of the color given to $x$. In particular its list $L_x$ of available colors has size at least two.

For two remaining vertices $x,y$, every choice of distinct colors in $L_x,L_y$ occurs together. The partial assignment stays proper and so extends greedily. Consequently the two component functions agree across every edge of the bipartite graph joining unequal colors from the two lists. This graph is connected unless the lists consist of the same two colors. Indeed if either list has size at least three then any two colors in the other list have a common neighbor. For two distinct lists of size two there are at least three of the four possible edges.

Thus every pair of remaining vertices has the same two-element list, and they must take different colors. Even one realizable equal choice would join the two components of the list graph. A completion exists, so there are at most two remaining vertices. When there are two, the possible assignments are related by a swap. When there is one, a single recoloring suffices. Both contradict the choice of the partial assignment.

## Changing one prescribed color

**Lemma 2.** Let two proper partial colorings of $G$ on the same domain differ only at $x$, from color $a$ to color $b$. There are full proper extensions such that every further difference is in the opposite direction, from $b$ to $a$.

Extend the colorings in parallel in any common order. Always use a common available color if possible. We claim that at every step without a common choice, each coloring has just one available color, respectively $b$ and $a$.

To see this, observe that a vertex $y$ inserted with only one available color in one of the two executions can never occur in a later edge forbidding a color in that execution. When $y$ was inserted there were $k-1$ forbidden colors, witnessed by edges using the $k-1$ different types. A later forbidding edge containing $y$ has all its previously colored vertices in the color of $y$. It meets the earlier witness of its own type exactly at $y$, since that witness has a different color off $y$ and does not contain the later uncolored vertex. This is impossible.

Inductively the earlier added vertices colored differently were all forced in both executions. Thus any edge forbidding a color in just one execution must use $x$ to account for the difference. The only color that can be forbidden just in the first is $a$, and the only one just in the second is $b$. If there is no common available color, the two nonempty lists must be $`\{b\}`$ and $`\{a\}`$ respectively. This proves the claim and the lemma.

## Proof of the theorem

Suppose $H$ admits no proper $k$-coloring. Call an edge of $F$ active at a partial coloring if it has not yet seen two colors. For any proper partial coloring $p$ of $G$ with intersecting active family, every full proper extension on $G$ has a monochromatic edge of $F$. All such edges in one extension have a single color because they intersect.

In fact this color is the same in all extensions. By Lemma 1 it suffices to check one move. An old and a new monochromatic witness meet in at least two vertices, since both were active at $p$ and belong to one type. This holds also for coincident witnesses. A change of the witnessed color would require the same ordered change on at least two vertices, impossible for a single recoloring or a swap. Denote the resulting color by $f(p)$.

If at least one color is unused by $p$, then **the witnessed color cannot be a used color**. Suppose it is a used color $a$. Let $b$ be unused. Replace the occurrences of $a$ by $b$ one vertex at a time. All these partial colorings of $G$ stay proper. Their active families are contained in the original one, since two different original colors always remain different.

At any step take the two extensions in Lemma 2. If the old witnessed color is $a$, it cannot change. An old and a new witness again have at least two points in common. Only one vertex changes away from $a$, since all the additional changes are from $b$ to $a$. Thus the witnessed color remains $a$ throughout. But at the end the prescription is obtained from $p$ by transposing $a,b$, so by color symmetry the witnessed color must be $b$. This proves the assertion.

For the partial coloring in the theorem there are at least two unused colors. Permuting them fixes the prescription, so $f(p)$ cannot be any unused color either. This is a contradiction.

## Checks and scope

In the boundary case of exactly $k-1$ prescribed colors, the same proof forces the unique missing color in every completion of $G$ if $H$ is uncolorable and the active family intersects. In particular all monochromatic witnesses must be entirely outside the prescribed domain. The odd complete graph construction above shows why that possibility matters. With two disjoint active edges, witnesses may have two different colors in one completion and the argument defining $f$ no longer works.

[Small-board checks](check_reconfiguration.py) enumerate the inclusion-minimal hypergraphs on four labeled vertices that admit the required type cover for two, three or four colors. The script tests connectivity of the extension graphs and searches all completions for the opposite changes in Lemma 2. It includes the odd example on four vertices, where two opposite changes are necessary. These checks are supplementary.

The proof uses the greedy bound from [Blázsik and Lemons](https://doi.org/10.1016/j.disc.2025.114810). [Issue #842](https://github.com/1337isnot1337/solved-conjectures/issues/842) records the [source and duplicate screen](https://github.com/1337isnot1337/solved-conjectures/issues/842#issuecomment-7653068869) and [initial reconfiguration argument](https://github.com/1337isnot1337/solved-conjectures/issues/842#issuecomment-7654012885). Further searches on 12 December for reconfiguration, swaps, intersecting types and small color classes found no answer to the full question. This was a bounded search. Written proof by OpenAI Codex for Cinna Davis, with author checks only. No independent review or formal verification. The general even case remains open here.
