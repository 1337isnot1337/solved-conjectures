# A uniform quasipolynomial bound for tree chromatic Ramsey numbers

**Partial result for [Question 4](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3) of Gyárfás, Riasanovsky and Sherman-Bennett.** For every fixed number of edges, we replace an exponential dependence on the number of edge colors by a quasipolynomial one, simultaneously in all uniformities. A large class of trees has a polynomial bound. A bound linear in both parameters with a constant independent of the uniformity remains open here.

**Update.** A [polynomial bound](POLYNOMIAL.md) now holds for every fixed number of edges, with no branching restriction. The argument below gives the earlier bounds and motivates the refinement used there.

**Second update.** The [linear bound in the number of edge colors](LINEAR.md) gives $`\chi(T,t)\le2+32tk^5`$ uniformly in the edge size for every tree with $`k\ge2`$ edges. This uses a single palette and improves the dependence on both parameters for trees of large depth. The conjectured absolute $O(tk)$ bound is still open here.

**Third update.** At bounded edge depth $h$ and bounded number $b$ of connectors per edge, [choosing the order of extensions](HEIGHT.md) gives $`\chi(T,t)\le 2+8192 b^2(h+1)^6 tk`$. This is linear in both parameters with no bound on the vertex degrees or the edge size. See the [finite checks](check_height.py).

## Statement

An $r$-uniform tree is a hypergraph whose incidence graph is a tree, with $r\ge2$. A proper vertex coloring, also called a weak coloring, makes no edge monochromatic. The chromatic Ramsey number $\chi(T,t)$ is defined using $t$ colors on the edges of the host and its weak vertex chromatic number. We prove the following stronger threshold statement in which a host of any larger chromatic number also works.

Let $T$ have $k\ge2$ edges. A vertex belonging to at least two edges is a connector. Let $b$ be the largest number of connectors on one edge. Root the incidence tree at an edge node. The level of an edge is half its distance from the root. Let $h$ be the maximum level. Put $q=t(k-1)+1$ and define

```math
\begin{aligned}
 D_1(t)&=1,
 \\ D_b(t)&=2+\sum_{p=2}^{b-1}
 \left\lceil 2^{s_p}(1+s_p\log(2t))\right\rceil
 \quad (b\ge2),\qquad s_p=\min(p,t).
\end{aligned}
```

Here $\log$ is natural and an empty sum is zero.

**Theorem.** If a finite $r$-uniform hypergraph has a $t$-edge-coloring with no monochromatic $T$, it admits a proper vertex coloring with at most $q^{hD_b(t)}$ colors. In particular,

```math
\chi(T,t)\le 1+q^{hD_b(t)}.
```

Both $b$ and $h$ are at most $k-1$, so this is $\exp(O_k(\log^2(t+1)))$, independently of $r$. For $b\le2$ the exponent on $q$ is at most $2h$. For example, a three-edge loose path has $h=1$ when rooted at the middle edge, giving $1+(2t+1)^2$. A star gives the known bound $q+1$.

## Refining a partition

Call the given edge colors *labels*. Split the vertices successively into finer cells, starting with a single cell. One pass splits every current cell into at most $q$ child cells. For each current cell $U$, choose an order and assign its vertices subcolors from $1$ to $q$ in that order.

At $x$, for each label $i$ let $B_i(x)$ consist of the subcolors $c$ such that some edge of label $i$ in $U$ contains $x$ and has all other vertices already assigned $c$. Forbid every color in $B_i(x)$ if its size is at most $k-1$, and forbid none on account of that label otherwise. The union of forbidden colors has size at most $t(k-1)$. Choose any remaining color.

If $B_i(x)$ has size at least $k$, mark $x$ for label $i$ and remember this pass, its cell $U$ and one witnessing edge for each of $k$ distinct subcolors. The crucial property is as follows.

> Whenever an edge of label $i$ stays inside a child cell, its last vertex in the order receives a mark for $i$ in this pass. Each witness for that mark contains the marked vertex, and its other $r-1$ vertices lie together in one child cell of $U$. The $k$ available child cells are distinct.

Indeed, the subcolor of the surviving edge belongs to the set examined at its last vertex, so that set could not have been forbidden.

## Getting enough connectors

A round consists of $D_b(t)$ passes. Marks accumulate within the round. We start a new set of marks in each round, retaining records of the earlier rounds. Our aim is that every edge contained in a cell after a round has at least $b$ vertices marked that round for its own label.

For $b=1$ one order suffices. For $b\ge2$ use any order followed by its reverse, restricted to the new cells. A surviving edge has both endpoints in this order marked, distinct since $r\ge2$.

Suppose we have guaranteed $p$ marked vertices per surviving edge, with $2\le p\lt b$. Freeze the current mark sets as bit strings of length $t$, one per vertex. We use orders of these strings, breaking ties arbitrarily. In each order we run a pass on the cells then present. New marks accumulate but do not affect the frozen strings in this step.

There is a family of at most

```math
\left\lceil 2^s(1+s\log(2t))\right\rceil,\qquad s=\min(p,t),
```

binary rows of length $t$ realizing every prescribed pattern on at most $s$ positions. To see this, choose that many independent uniform rows. For a particular prescription on $s$ positions the probability of missing it is at most $\exp(-N/2^s)$ for $N$ rows. There are at most $(2t)^s$ such prescriptions. The union bound is at most $1/\mathrm e$. Shorter prescriptions extend to length $s$.

Each row defines a lexicographic order with its bit at each coordinate preferred, meaning placed later. Given any string $u$ and up to $p$ other strings different from $u$, there is a row placing $u$ later than all of them. Prescribe the bit of $u$ at the first difference with each competitor. Repeated prescriptions at a position agree.

Now consider an edge of label $i$ surviving this whole step. If it already had more than $p$ marked vertices we are done. Otherwise it had exactly $p$. Choose a vertex unmarked for $i$ at the freeze, possible since $p\lt b\le r$. Its string differs in coordinate $i$ from the strings of all $p$ marked vertices. Some row puts it after all of them. The last vertex of the edge for that row was therefore unmarked for $i$ at the freeze, whether or not it is the particular vertex we chose. This gives an additional mark. Induction proves the aim of the round.

## Embedding the tree

Run $h$ rounds. Suppose an edge $E$ of label $i$ remains inside a final cell. Use $E$ as the image of the root. Assign its connectors to distinct vertices marked for $i$ in round $h$.

Work outwards by levels. To attach a child edge at a connector with image $x$, use a witness of the mark at $x$. At level $j$ of the new edges we use round $h-j+1$. For each level, process all requests in decreasing order of their recorded pass within the round, breaking ties arbitrarily. Several children at the same connector use the same mark.

Here is why every attachment can be made disjoint from the old vertices except for $x$. Consider the partition just after the pass of the current mark, across the whole vertex set. The root occupies one cell. Every edge already attached used this pass or a later pass. When it was added, its vertices other than its attachment vertex lay together in a cell of that pass, hence in one cell of the present partition by refinement. Its attachment vertex was already present. Thus each attached edge added at most one occupied cell of the present partition. Before any request there are at most $k-1$ embedded edges, so at most $k-1$ occupied cells. At least one of the $k$ witness choices has all its other vertices in an unoccupied cell. Choose it.

If the new edge will have children, its witness lies entirely in the cell in which the mark was created. In particular it survived the preceding round. So it has at least $b$ marks for the correct label from that preceding round. At most one of those vertices is its attachment vertex, leaving at least $b-1$ choices for its new connectors. The target edge needs at most this many because its attachment vertex is itself a connector. Assign those connectors and extend to a bijection on the remaining vertices of the edge. All children sharing the attachment vertex belong to the same sibling group in the rooted incidence tree, so no new assignment at that vertex is needed.

This embeds a copy of $T$ in label $i$, a contradiction. The partition at the end therefore gives a proper coloring with the stated bound.

## Attribution and limits

[Gyárfás, Riasanovsky and Sherman-Bennett](https://doi.org/10.1016/j.disc.2016.08.029), Proposition 2 of the journal paper, give $k^t+1$. The [preprint](https://arxiv.org/abs/1509.00551) predates the addition of Question 4. For fixed $r$ the auxiliary graphs of [Bohman, Frieze and Mubayi](https://homepages.math.uic.edu/~mubayi/papers/FinalHypchrom.pdf#page=13) immediately give $2t(r-1)(k-1)+2$ by taking their union. This dependence on $r$ is why we study the uniform question. For one label, see [Loh](https://www.math.cmu.edu/~ploh/docs/research/20090525-hypertrees.pdf) and [Gyárfás and Lehel](https://www.renyi.hu/~gyarfas/Cikkek/140_treesingreedy.pdf). The greedy witnesses and [binary covering arrays](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=51256) are existing ideas. The argument above uses successive partitions and the reverse order of the recorded passes to combine them.

The [screening record](https://github.com/1337isnot1337/solved-conjectures/issues/1732) gives sources and limitations of the 12 December 2026 search. Additional searches for polynomial and quasipolynomial variants did not locate this bound. The [star result](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/gyarfas-one-intersection/STARS.md) is separate. This is a written research proof with author checks only, no independent review and no Lean verification.
