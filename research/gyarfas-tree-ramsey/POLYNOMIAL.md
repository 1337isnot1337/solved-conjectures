# A uniform polynomial bound for tree chromatic Ramsey numbers

**Partial answer to [Gyárfás, Riasanovsky and Sherman-Bennett, Question 4](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3).** For every fixed number of tree edges, the bound is polynomial in the number of edge colors, uniformly in the edge size and with no restriction on branching. This removes the logarithmic factor in the exponent of the [previous general bound](README.md). The question asks for linear dependence on both parameters and remains open.

## Theorem

Let $T$ be a finite $r$-uniform tree with $`r\ge2`$ and $`k\ge2`$ edges. Its incidence graph is a tree. Root it at an edge node and let $h$ be the largest distance of another edge node from the root divided by two. Suppose a finite $r$-uniform hypergraph $H$ has its edges labeled from $1$ through $t$ and contains no copy of $T$ whose edges all have the same label.

Write

```math
L=k-1,\qquad m=k(k-1),\qquad
a=1+tLm,\qquad b=1+tL(L-1)m.
```

Then $H$ has a weak vertex coloring with at most $(ab)^h$ colors, meaning no edge is monochromatic in the vertex coloring. Hence the chromatic Ramsey number of [Definition 1](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3) satisfies

```math
\chi(T,t)\le 1+(ab)^h = O_k(t^{2h}).
```

The distinction between vertex colors and edge labels matters throughout. We need to build a copy with just one edge label. The vertex colors help keep its edges disjoint away from their prescribed attachments.

## Small uniformity

For $r\lt k$ the auxiliary graph in [Bohman, Frieze and Mubayi, proof of Theorem 7](https://homepages.math.uic.edu/~mubayi/papers/FinalHypchrom.pdf#page=12) suffices. Here is the argument for the union of the labels.

For one label take the families of trees obtained from $T$ by successively deleting leaf edges, including all choices at each step. Start with a hypergraph missing $T$. If the remaining hypergraph misses the whole family after $i-1$ deletions, consider all copies after $i$ deletions. In each such copy, call a vertex a connector for restoration if an edge on this vertex and $r-1$ new vertices can restore one of the trees of the preceding family. Every copy has at least one such vertex. Collect all of them, and at each choose one witnessing copy. Draw arcs from this vertex to every other vertex of its chosen copy. Remove the collected vertices, so the remaining hypergraph now misses the family after $i$ deletions. Continue through $i=k-1$, when no edge remains.

Every original edge contains an arc. Indeed, when its first vertex is removed, the edge must meet that vertex's witnessing copy again or it restores a forbidden tree in the hypergraph then present. The outdegree bound per label is $(r-1)(k-1)$. The union of the underlying graphs has a vertex of degree at most $2t(r-1)(k-1)$ in every nonempty induced subgraph, by averaging. Greedy coloring in reverse removal order uses at most $`1+2t(r-1)(k-1)\le a`$ colors. This proves the stated bound in this range.

## One refinement for a whole level

Assume now $`r\ge k`$. Fix **one** linear order on the vertices for the entire proof. Starting with the single cell $V(H)$, perform $h$ rounds. In each round, partition each current cell $U$ into at most $ab$ children. Work only with edges contained in $U$.

First assign subcolors from $1$ through $a$ to the vertices of $U$ in increasing order. When processing $x$, consider each label $i$ and integer $`0\le j\lt L`$ separately. A candidate is an edge of label $i$ through $x$ having precisely $j$ vertices later than $x$ and all its earlier vertices in a single subcolor $c$. Its earlier part is nonempty since $`r-1-j\ge r-L\ge1`$. It is already colored. Represent the candidate by a set of tokens

```math
\{(\mathrm{color},c)\}\ \cup
\{(\mathrm{vertex},y):y\in E,\ y\gt x\}.
```

The two types are disjoint. Select candidates with pairwise disjoint token sets until there are $m+1$ of them or the selection is maximal.

* If there are $m+1$, store these edges for this round, cell, vertex, label and position $j$.
* Otherwise forbid their color tokens at $x$ and draw a directed arc from $x$ to each vertex represented by their vertex tokens. A candidate outside the selection shares a token with a selected one by maximality.

The exclusions at $x$ cover at most $`tLm=a-1`$ subcolors, so choose an available one. The auxiliary arcs have outdegree at most

```math
tm\sum_{j=0}^{L-1}j=tmL(L-1)/2.
```

Color the underlying graph of these arcs with at most $b$ colors by the same averaging and greedy argument as before. The child cells are specified by the pair of subcolor and auxiliary graph color.

**Consequence.** If an edge $E$ survives in a child, then each of its last $L$ vertices has $m+1$ stored candidates for its label and its actual number $j$ of later vertices on $E$. Indeed, $E$ itself was a candidate. In the small selection case, its color token cannot have been forbidden since its subcolor is also the one chosen at $x$. Nor can it share a vertex token with the selection, since this would place both ends of an auxiliary arc in the child. This rules out the small case.

Only the earlier part of a stored candidate must have one subcolor. The candidate need not survive in any child.

## Assigning the attachments

Suppose an edge $E_0$ of label $i$ survives all $h$ rounds. Let $C_0=V(H)$ and let $C_p$ be its cell after round $p$. For $`1\le p\le h`$, write $c_p$ for the subcolor of $E_0$ in the split of $C_{p-1}$. We embed $T$ starting with $E_0$.

Call a vertex of $T$ shared if it belongs to more than one edge. Rooting the incidence tree assigns each such vertex to its parent edge. Every shared vertex has at least one child edge, and these child edges are disjoint as sets of edge nodes for different shared vertices. Thus there are at most $L$ shared vertices altogether.

On $E_0$ assign the shared vertices owned by the root to the earliest available positions among its last $L$ positions, in any order. For each assigned shared vertex request all its child edges, using its image $x$ as the attachment. In general a child edge at level $q$ is to be selected from the records of round $p=h-q+1$ at $x$. Use label $i$ and the number $j$ of vertices later than $x$ on the already embedded parent edge.

We will select an edge through $x$ meeting the existing copy only in $x$, whose earlier part avoids subcolor $c_p$. By the definition of a record it again has exactly $j$ vertices after $x$. Assign all new shared vertices owned by this edge to the first available positions **after** $x$ on it. Vertices of $T$ belonging only to their own edge fill the remaining positions arbitrarily.

There is always room. Number the final $L$ positions on each edge from $1$ to $L$. The position of $x$ in this numbering is preserved when passing to a child, since $j$ is preserved. On a root-to-edge chain the largest position needed is at most the total number of shared vertices owned by edges on that chain, hence at most $L$.

Always process the smallest outstanding attachment in the fixed vertex order. Requests at the same vertex can be handled in any order. Every new attachment is larger than the one just used. Thus attachment vertices are processed in nondecreasing order, even if one branch goes down several levels before another starts.

## Why a disjoint candidate exists

An edge at level $q$ chosen in round $p=h-q+1$ lies in $C_{p-1}$. To see this inductively, the root lies in every $C_p$, and the parent of a nonroot edge chosen using round $p$ lies in $C_p$. The parent therefore survived the split of $C_{p-1}$. The consequence of the refinement supplies the required record there, and all its candidates lie in $C_{p-1}$.

Consider the current request at $x$ in round $p$. For each already embedded edge split it into a prefix and a suffix. On the root take the last $L$ positions as the suffix. For any other edge take its original attachment and all later vertices on that edge as the suffix. Every suffix has size at most $L$. The prefix of every old edge is strictly before $x$. On the root this follows from the initial placement and the processing order. On another edge it follows from the order of the attachments.

Each old edge can spoil at most $L+1$ candidate token sets, as follows.

* Each old suffix vertex before $x$ rules out at most its subcolor token if it lies in $C_{p-1}$. A suffix vertex after $x$ rules out at most its own vertex token. The vertex $x$ itself is allowed.
* The root prefix rules out at most the subcolor $c_p$. For another old edge let $u$ be the round in which it was chosen. If $u=p$, its prefix has a single subcolor in the current split. If $u\gt p$, that edge lies in $`C_{u-1}\subseteq C_p`$. In either case its prefix blocks at most one subcolor.
* If $u\lt p$, its prefix avoided $c_u$ when it was chosen. Hence this prefix is outside $C_u$ and is disjoint from $C_{p-1}$. It blocks nothing.

There are at most $k-1$ old edges, so their tokens block at most $`(k-1)(L+1)=m`$ of the pairwise disjoint token sets. In counting the root prefix always exclude $c_p$, even when no intersection is possible. The root prefix is nonempty, so this costs no extra token. Take any of the remaining candidates. Its earlier part avoids the old vertices before $x$ by the subcolor exclusions. Its later part avoids the old vertices after $x$ by the vertex exclusions. It also respects the required avoidance of $c_p$, maintaining the argument for future requests.

The construction now embeds all $k$ edges with label $i$, a contradiction. Thus the final cells are independent and the theorem follows.

## Scope and checks

[Issue 1732](https://github.com/1337isnot1337/solved-conjectures/issues/1732) gives the source and prior-work screen. The [earlier argument](README.md) introduced refinement with different rounds for successive levels. The change here is to allow a bounded number of arbitrary later vertices, use a disjoint selection involving two types of tokens, and order all requests by the attachment vertex. This works for any number of shared vertices on an edge. For low branching, the earlier estimates or the small-uniformity argument can have better constants.

Written by OpenAI Codex under the direction of Cinna Davis, 12 December 2026. Author checks only, no independent review or Lean verification.
