# The sharp bipartite bound and rules for colouring projected cuts

OpenAI Codex and Cinna Davis, 27 December 2026.

We continue the [four-coordinate test](https://github.com/1337isnot1337/solved-conjectures/blob/43a8cc0c229952da2125ee4f3185a43aa1330d49/research/set-defined-shift-witness/FIBRES.md) for [Conjecture 1.11](https://arxiv.org/pdf/2607.23754v2#page=8) of Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev. This note gives the sharp answer when all projected cuts are bipartite. For the remaining cases it gives equivalent forms of the problem in terms of how the colourings can depend on the cut.

## 1. Setup

Let $\pi:V(P)\to U$ partition a finite simple graph into independent sets, its fibres. Give $U$ a linear order. The projection $G$ on $U$ has every pair of fibres joined by an edge of $P$. For bits $x$ on $V(P)$ let $G_x$ be the projection using only edges whose bits differ. Set $K=\max_x\chi(G_x)$.

Orient the edges of $P$ by fibre order. They form the vertices of $D$ with an arc from $(p,q)$ to $(r,s)$ if $\pi(q)=\pi(r)$ but $q\ne r$. Colours of $D$ are proper on its underlying graph. This graph is triangle-free. Bounded $K$ is equivalent to bounded chromatic numbers of induced shift digraphs in $D$ by [Section 1 of the earlier note](https://github.com/1337isnot1337/solved-conjectures/blob/43a8cc0c229952da2125ee4f3185a43aa1330d49/research/set-defined-shift-witness/FIBRES.md#1-reading-shifts-from-cuts).

## 2. Bipartite cuts

**Theorem.** If $K\le2$, then $\chi(D)\le3$. The bound is attained.

Call an edge of $P$ above an edge of $G$ a representative. Choose one representative for each edge of an odd cycle of $G$. At each fibre of the cycle the two incident representatives must meet at the same vertex of $P$. Otherwise the chosen edges form paths, so one cut of $P$ contains all of them and its projection contains the odd cycle. The choices were arbitrary. Thus the cycle uses a single fixed vertex in each of its fibres for all choices of representatives.

In fact every nonbipartite block of $G$ uses one fixed vertex per fibre, throughout the block. Here a block is a maximal 2-connected subgraph or a bridge. Start with an odd cycle and grow the subgraph by adding paths with distinct endpoints in the old subgraph and all internal vertices new. While vertices remain to be added, any outside component in the block has neighbours at two or more old vertices by 2-connectivity, so such a path exists. Add remaining edges one at a time.

At every stage there are simple paths of both parities between each two distinct old vertices. This holds on the initial cycle. When a path is added, a new vertex can reach an old one through an endpoint different from that old vertex, using the two previous parities. For two new vertices use disjoint segments to the two ends, joined by old paths of both parities. Thus any new path, including a single edge, forms an odd cycle with an old path. The cycle observation forces its representatives to use the old choices at both ends and unique choices at the new vertices. This proves the block assertion.

Use a palette of three colours. Root each component of the block and cut vertex forest at an arbitrary block, ignoring isolated vertices of $G$. Enter a block at its parent cut vertex $v$, or at an arbitrary vertex of a root block. Prescribe two distinct colours $\alpha,\beta$ for the edges of this block going out of and into $v$, respectively. In a root block the prescription is arbitrary.

* For a bipartite block, use $\alpha$ on edges starting on the side of $v$ and $\beta$ on the rest.
* For a nonbipartite block, follow the prescription at $v$ and use $\alpha$ on all remaining edges. There is no arc of $D$ between representatives within this block, by the fixed-vertex assertion.

At any other cut vertex $w$ of the block, let $I,O$ be the sets of colours on the incoming and outgoing edges just coloured there. In the bipartite case each has at most one colour. In the other case, only the edge to $v$ could have supplied a second colour and only in one direction. Thus $|I|,|O|\le2$ and at least one has size at most one. Choose distinct new prescriptions at $w$, the outgoing one outside $I$ and the incoming one outside $O$. Use these same two prescriptions in all child blocks at $w$. This prevents monochromatic arcs between blocks, including between siblings. At the chosen vertex of the root block the initial prescription itself can be reused. All arcs are accounted for, proving the bound.

For sharpness take the projected triangle $1,2,3$ in increasing order with one vertex per fibre for its representatives. Attach four pendant edges to the projected graph, using distinct new leaves ordered so that the edges enter 1, enter 2, leave 2 and leave 3. In $P$ each attachment uses a fresh vertex in the corresponding triangle fibre, different also for the two attachments at 2. Every projected cut misses a triangle edge and is bipartite. Name the four attachments $i_1,i_2,o_2,o_3$ in the order specified. The underlying graph of $D$ is the seven-cycle
$$
 12,\ i_1,\ 13,\ o_3,\ 23,\ i_2,\ o_2,\ 12 .
$$

## 3. Dependence on the cut

A rule assigns a proper colouring $f(x)$ of $G_x$ for every bit vector $x$. Write $f_v(x)$ for the colour at a fibre $v$. A rule is local if $f_v$ uses only bits in that fibre. It is affine if the colours are binary vectors and each output bit is an affine function over the two-element field of the entire input.

**Theorem.** The following boundedness properties of a family of partitioned graphs are equivalent.

1. The digraphs $D$ have bounded chromatic number.
2. There are local affine rules with bounded output length.
3. There are local rules with bounded palette size.
4. There are affine rules with bounded output length, with no locality assumption.

For $1\Rightarrow2$, take a fixed proper $q$-colouring of $D$. Use two bits per colour. For a given colour, each fibre has one of the following statuses among edges of that colour.

* Only outgoing edges, or no edges. Assign $00$.
* Only incoming edges. Assign $01$.
* Both. All incident edges of the colour must then use one vertex $p$ there, to avoid a monochromatic arc. Assign $(1,x(p))$.

For an edge in the cut, the two statuses either already distinguish its ends or both are mixed and the last bits differ. These rules are local and affine. Both $2\Rightarrow3$ and $2\Rightarrow4$ are immediate.

For $3\Rightarrow1$ suppose the palette has size $r$. For each fibre $v$, choose a most frequent output $c_v$ over all bit assignments in the fibre. Mark the input positions forced to a particular bit when this output occurs. There are at most $\lfloor\log_2 r\rfloor$ marks per fibre by counting assignments. For an edge $pq$ between fibres $v,w$ with $c_v=c_w$, the bits at $p,q$ must both be forced and equal. Indeed the two local assignments may be chosen independently, and different bits would contradict properness. Deleting the marks therefore leaves a graph coloured by $v\mapsto c_v$. We have $K\le r$, so [the deletion criterion](https://github.com/1337isnot1337/solved-conjectures/blob/43a8cc0c229952da2125ee4f3185a43aa1330d49/research/set-defined-shift-witness/FIBRES.md#2-a-deletion-criterion) gives the assertion.

For $4\Rightarrow1$ let the output length be $d$. Fix an edge $pq$ between fibres $v,w$. The affine difference $f_v(x)+f_w(x)$ never vanishes on the affine hyperplane $x(p)+x(q)=1$. Its image there is an affine subspace missing zero. Thus some linear functional $\lambda$ on the output space is identically one on that image. Indeed choose a functional vanishing on its translation space and equal to one at a representative. Assign the edge to this nonzero $\lambda$.

For each of the at most $2^d-1$ functionals the assigned edges have bipartite cut projections, coloured by $\lambda f_v(x)$ for every $x$. Section 2 gives a 3-colouring of their induced subdigraph. Use separate palettes to obtain
$$
 \chi(D)\le3(2^d-1).
$$

## 4. A condition at just one input

Suppose a rule with $r$ colours has a single input $x_0$ such that, for each fibre $v$, flipping one bit can change $f_v(x_0)$ at at most $a$ input positions. Those positions may be anywhere. Then $\chi(D)$ is bounded in terms of $r,a$.

Let $L_v$ be the positions where such a flip changes the output at $v$. Delete from each fibre $v$ its own members of $L_v$. On a remaining edge $pq$ between fibres $v,w$ of equal colour at $x_0$ we have $x_0(p)=x_0(q)$. Flipping $q$ puts the edge into the cut and leaves $f_w$ fixed. Hence $q\in L_v$. Distinct neighbouring fibres require distinct such positions. Within each colour at $x_0$ the remaining projection therefore has maximum degree at most $a$. This gives an $r(a+1)$-colouring of the remainder. Apply the deletion criterion with $K\le r$.

Conversely the local affine rules in Section 3 read at most $q$ bits at each fibre, at every input. Consequently a counterexample for this test would require that even at one input no globally bounded rule can have uniformly bounded sensitivity across the fibres. We have no proof that such a rule always exists.

## Scope

This is partial progress for [issue 1864](https://github.com/1337isnot1337/solved-conjectures/issues/1864). The conjecture has a universal quantifier over hereditary set-defined classes. We have not deduced the affine hypothesis from a uniform bound on the chromatic numbers of the projected cuts. The independent written check of the earlier note covered the mixed-vertex and deletion arguments and its two counting bounds. The present extensions have author checks only. No Lean verification or external refereeing is claimed.
