# A uniform linear bound in the number of edge colors for tree chromatic Ramsey numbers

**Partial answer to [Gyárfás, Riasanovsky and Sherman-Bennett, Question 4](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3).** We get linear dependence on the number of edge colors and polynomial dependence on the tree size, with one bound for all uniformities. The question of an absolute constant times the product of the two parameters remains open here.

## 1. Statement

An $r$-uniform tree has a tree as its incidence graph. Let $T$ be such a tree with $`r\ge2`$ and $`k\ge2`$ edges. Call a vertex shared if it belongs to at least two edges. Let $b$ be the maximum number of shared vertices on any one edge of $T$. Write $t$ for the number of available **edge labels**. We use **color** for a vertex color. A weak coloring means no edge has all its vertices the same color.

**Theorem.** A finite $r$-uniform hypergraph $H$ whose edges have $t$ labels and which contains no copy of $T$ in one label has a weak coloring with at most

```math
 1+32t b^2 k^3
```

colors. In particular, with the conventions of [Definition 1 in the journal paper](https://doi.org/10.1016/j.disc.2016.08.029),

```math
 \chi(T,t)\le 2+32t b^2 k^3 \le 2+32t k^5.
```

Indeed, rooting the incidence tree at an edge, every shared vertex has at least one child edge. These child edges are distinct for distinct shared vertices, so $`1\le b\le k-1`$. When $r=b$, use the [fixed-uniformity bound](#7-the-auxiliary-graph-bound) from the auxiliary graph argument of Bohman, Frieze and Mubayi. It gives at most $`1+2t(r-1)(k-1)`$ vertex colors. We can assume $`r>b`$ below.

The [previous uniform polynomial bound](https://github.com/1337isnot1337/solved-conjectures/blob/0075babc110d4c0e6d1d72ec1d32eb2489b1ff8a/research/gyarfas-tree-ramsey/POLYNOMIAL.md) introduced a different palette for each level and another coloring for pairs. Here we handle the pairs while choosing the vertex order. We keep actual copies of branches, each with a description whose size is independent of $r$. To fit several branches together we maintain probability distributions on the copies. The distributions are finite and used only to prove existence.

## 2. Inequalities announced while coloring

Call a vertex free until it receives its permanent color. At any stage we may forbid colors at free vertices and demand different colors on pairs of free vertices. Write a pair request as an arc $`x\to y`$ with a designated tail. The requests can depend on everything already colored. Suppose that over the entire process each vertex has at most $A$ color exclusions and issues at most $D$ arcs as tail. Once all requests at the current stage have been made, we may choose which free vertex to color next.

**Lemma.** A palette of $`1+A+2D`$ suffices.

Charge each new arc to its tail. Among the arcs with both ends free and still charged to their tails, find a directed cycle if there is one. Transfer each charge on this cycle to the head of its arc. Every vertex keeps the same number of charges. Iterate until there is no cycle, which terminates since each transfer removes an arc from consideration permanently. Keep these charges even at later stages. Each vertex holds at most $D$ charges, since only issuing a new arc can increase its total.

Choose a sink in the remaining acyclic digraph of arcs charged to their tails on the free vertices. Every arc from this sink to another free vertex is already charged at its head. Consequently, when we color any vertex, each arc to it from an earlier vertex is charged here. These arcs exclude at most $D$ colors. The arcs from it to earlier vertices exclude at most another $D$, by the bound on all arcs it issued. Choose a color outside these exclusions and its at most $A$ directly forbidden colors. This proves the lemma.

## 3. Exposing edges and keeping copies

Root the incidence tree of $T$ at an edge $e_0$. Each nonroot edge $e$ determines a branch consisting of that edge and all its descendants, with the vertex of attachment to its parent included as the **anchor**. Its size $s$ counts edges. On the first edge of this branch, all shared vertices other than the anchor lie below it. At each of these vertices there can be several child branches with this same vertex as anchor. On the root edge we use all its shared vertices for the child branches. In either case, if their sizes are $`s_1,\ldots,s_m`$, then $`s=1+\sum_i s_i`$, taking $s=k$ for the whole tree.

Process a host edge $E$ **once**, just when it has exactly $b$ free vertices. All edges reaching this point are processed before we choose the next vertex in the lemma. The other $r-b$ vertices form its nonempty prefix. If the prefix is not monochromatic, ignore the edge. Otherwise denote the prefix color by $c$, the free set by $S$ and the edge label by $a$. We can also ignore $E$ if $c$ is already forbidden at a vertex of $S$ or an arc has been requested between two vertices of $S$. The coloring lemma makes each of these reasons permanent.

For each free $x$, label $a$ and nonroot edge $e$ of $T$, keep a list for copies of its branch in label $a$ anchored at $x$. Set

```math
 M=16 b k^2,\qquad p_s=\frac{s}{M}\left(1+\frac{s}{k}\right).
```

Each list gets at most $M$ records. Each record has a fixed first edge and a probability distribution on copies of the branch using this first edge. The distribution is fixed when the record is made. A full list is sampled by taking a uniform record and then sampling its distribution. The copy remains a copy of the same labeled tree no matter how the coloring later proceeds.

Here is the information we retain on a copy. When an edge is used as the first edge of a branch, its anchor is free. Apart from the anchor it contributes its already colored prefix and the $b-1$ other free vertices, called exceptions. Use one **color token** for the color of that prefix and one **vertex token** for each exception. Keep all these tokens unchanged, even after an exception receives a color. The descendants contribute their own tokens. Thus the vertices of a copy except its anchor are partitioned into $s$ monochromatic blocks and $(b-1)s$ individual exceptions. A shared vertex is counted on the edge where it first appears, and is the omitted anchor on any child edge there.

We maintain the following bound on each full list for branches of size $s$.

> For any specified token of either kind, its expected multiplicity in a sample is at most $p_s$.

The two kinds of tokens are distinct. The bound applies to an individual color or an individual vertex. It does not bound the size of a monochromatic block.

For a full list $L$ and a color $c$, define $`w_L(c)`$ at the current stage to be the expected number of prefix blocks of color $c$ plus the expected number of exceptions **already colored** $c$. Once the list is full these quantities are nondecreasing for each $c$, and

```math
 \sum_c w_L(c)\le bs.
```

This extra accounting matters. Many earlier exceptions could acquire the same color and subsequently belong to a single large prefix.

## 4. Selecting child branches

Consider an exposed edge $E$ as in Section 3. Use it as the first edge of a branch or of the whole tree, assigning its required shared vertices to distinct members of $S$. This is possible by the definition of $b$, with any prescribed $`x\in S`$ as anchor in the branch case. Assign vertices that occur only on this edge to the remaining positions arbitrarily.

Suppose each required child list $L_i$ at its assigned anchor is full, satisfies the token bound, and obeys

```math
 w_{L_i}(c)\le\frac{s_i}{8k^2}.
```

Sample the child copies independently. We need their vertices apart from their anchors to avoid $E$ and to be pairwise disjoint. Put

```math
 \Delta=s^2-1-\sum_i s_i^2
       =2\sum_i s_i+2\sum_{i\lt j}s_i s_j.
```

**Claim.** The probability of failure is at most $`\Delta/(4k^2)`$.

An intersection of child $i$ away from its anchor with the prefix of $E$ costs probability at most $w_{L_i}(c)$. Indeed it must involve either a block of the same color or an exception already colored $c$. An intersection with $S$ costs at most $b p_{s_i}$, since a free vertex cannot belong to an already colored block. Together these give at most

```math
 \frac{s_i}{8k^2}+\frac{2b s_i}{M}=\frac{s_i}{4k^2}.
```

For two children $i,j$, the following estimates concern only the vertices other than their respective anchors. A block of $i$ can meet a block of $j$ only if they have the same color. Conditional on the copy of $i$, the cost over all its blocks is at most $s_i p_{s_j}$. Each exception of $i$ costs at most $2p_{s_j}$, once for its actual vertex token in $j$ and once for its current color among the blocks of $j$ if already colored. Interchanging the roles covers any remaining intersections. Independence and a union bound give at most

```math
 2b(s_i p_{s_j}+s_j p_{s_i})\le \frac{8b s_i s_j}{M}
      =\frac{s_i s_j}{2k^2}.
```

Summing these estimates proves the claim. Anchors repeated among siblings are allowed, and all other intersections with anchors have already been included in the test against $E$.

In particular the probability of success is at least $3/4$. Condition on success to get a distribution on genuine copies, with the prescribed first edge. For the branch of size one there are no child choices and the same conclusion holds.

## 5. Processing one edge

For each exposed edge still requiring action, do the following in its own label $a$.

1. If **any** full list $L$ of branch size $s$ at some $`x\in S`$ in this label has $`w_L(c)>s/(8k^2)`$, forbid $c$ at $x$ and finish processing $E$.
2. Otherwise, among the lists in this label at vertices of $S$ that are not full, choose one of smallest branch size. Write $x$ for its anchor and $e$ for its branch. Every needed child branch has strictly smaller size, so its list is full at **every** possible attachment in $S$. Section 4 gives a distribution for a new record with first edge $E$. Append this record, forbid $c$ at $x$ and request all arcs $`x\to y`$ for $`y\in S\setminus\{x\}`$. Finish processing $E$.
3. If all these lists were full and step 1 did not apply, use $E$ as the root edge of $T$. Section 4 now produces the forbidden copy in label $a$.

In step 2 the new record uses a previously unused prefix color for the first edge in that list. None of its first-edge exceptions has occurred as a first-edge exception in an earlier record of the list. Otherwise the earlier color prohibition or arc between free vertices would already have disposed of $E$. Here an exception that has since been colored cannot occur in $S$.

We check the token bound by induction as lists become full. Fix one token and let $s$ be the branch size of the newly full list. The first edges contribute at most $1/M$ in expectation by the preceding distinctness. For a fixed record, before conditioning, the expected contribution of the children is at most $`\sum_i p_{s_i}`$. For a nonnegative random variable, conditioning on success increases this upper bound by at most the reciprocal of the success probability. Hence the expected multiplicity is at most

```math
 \frac1M + \frac{\sum_i p_{s_i}}{1-\Delta/(4k^2)}.
```

To see that this is at most $p_s$, first note that

```math
 p_s-\frac1M-\sum_i p_{s_i}=\frac{1+\Delta}{kM}.
```

With $`z=\Delta/(4k^2)\le1/4`$, the extra term is at most

```math
 \frac{z}{1-z}\sum_i p_{s_i}
 \le \frac{4z}{3}\frac{2k}{M}
 =\frac{2\Delta}{3kM}.
```

This proves the induction, including lists of single-edge branches. The estimate uses the sizes of the child branches and so incurs no exponential factor in the depth.

## 6. Counting requests

For each full list, step 1 can forbid at most $8bk^2$ distinct colors. Indeed the corresponding weights stay above $s/(8k^2)$ and their sum is at most $bs$. No color already forbidden here needs to be forbidden again. For a list that ever receives records, step 2 issues at most $M$ color exclusions and $(b-1)M$ arcs. There are $t(k-1)$ lists at each vertex. In the coloring lemma we may therefore take

```math
 A=t(k-1)(8bk^2+M),\qquad D=t(k-1)(b-1)M.
```

Step 3 cannot occur under the hypothesis. Each processed edge has a permanent reason to be nonmonochromatic. The lemma supplies a legal next choice until all vertices have been colored, with

```math
 1+A+2D=1+t(k-1)(32b^2-8b)k^2\le1+32t b^2 k^3.
```

This completes the proof.

## 7. The auxiliary graph bound

This is the application of [Bohman, Frieze and Mubayi, proof of Theorem 7](https://homepages.math.uic.edu/~mubayi/papers/FinalHypchrom.pdf#page=12) used in Section 1. Take $T_k=T$ and for $`j=k,\ldots,2`$ form $T_{j-1}$ by removing a leaf edge from $T_j$ and its $r-1$ private vertices. Let $u_j$ be the remaining vertex of that edge. Such a leaf exists by taking an edge farthest from a root edge in the incidence tree.

Work separately in each label, starting with its $T_k$-free hypergraph. Suppose the current hypergraph contains no $T_j$. Mark every vertex $x$ that occurs as the image of $u_j$ in some copy of $T_{j-1}$. For each marked vertex choose such a copy and direct an arc from $x$ to each of its other vertices. Every current edge through $x$ must contain at least one other vertex of this copy. Otherwise it would restore the deleted leaf and produce $T_j$. Remove all marked vertices. The remaining hypergraph contains no $T_{j-1}$.

After the last step no edge remains, so every original edge contains an arc. Each vertex issues arcs at most once per label and at most $`(r-1)(k-1)`$ of them that time. The undirected union of the arcs over all labels has average degree at most $`2t(r-1)(k-1)`$ in every induced subgraph. Successively remove a vertex of at most this degree and color in reverse order. This proves the claimed weak coloring bound.

See [sources and author checks](AUDIT.md) for the comparison with earlier results, the finite checks and the scope of the open question.
