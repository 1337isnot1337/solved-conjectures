# A mixed-block reduction for trees with several branching vertices

**Written partial result, 14 December 2026.** [Issue #332](https://github.com/1337isnot1337/solved-conjectures/issues/332)
tracks [ProofAtlas rank 93](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture)
and [Erdős problem 61](https://www.erdosproblems.com/61).
Write $`\mathrm{EH}(H)`$ for the assertion that every induced-$`H`$-free
graph of order $n\ge 1$ has a clique or a stable set of size at least
$`n^{c(H)}`$ for some constant $c(H)>0$. The conjecture asks for this for
**every** finite simple graph. It remains open in this investigation.

## Result

Let $T$ be a tree with a vertex $o$ such that every vertex of degree
at least three is either $o$ or a neighbor of $o$. Equivalently, start
with a star centered at $o$ and attach any number of disjoint pendant
paths of arbitrary positive lengths at each neighbor of $o$.
Call the attached paths arms, excluding the edges incident with $o$.
Suppose at least one arm is present. Choose a longest one
$`p_0p_1\cdots p_L`$ in order from its leaf, so $p_L$ is adjacent to $o$,
and put $F=T-p_0$.

**Theorem.** If $`\mathrm{EH}(F)`$ holds, then $T$ is wonderful in
the sense of [Huang, Ju and Zhou, Section 2.1](https://arxiv.org/abs/2606.06258v3).
The conclusion holds even without the anticonnectedness assumption on
the blocks.

**Consequence.** If all trees of the displayed form are generalized
nice in the sense of Section 3 of that paper, then they all have the
Erdős–Hajnal property. Indeed, a smallest counterexample cannot be a
star, since stars have the property by substitution. Deleting the
chosen leaf preserves the description with the same center, so $F$ has
the property. This gives leaf-reducibility and the theorem gives
wonderfulness. Lemma 1.12 of Huang, Ju and Zhou now applies.

This consequence would also cover every tree of radius at most three.
At each vertex at distance two from a center, keep just one child if
there are any. The remaining tree has the displayed form. Restore the
other children by substituting independent sets for these leaves.
Here and below we use the [Alon–Pach–Solymosi substitution theorem](https://doi.org/10.1007/s004930100016).
In particular, the unresolved hypothesis in this reduction concerns
generalized niceness. It is a separate condition on large induced
subgraphs, stated in [Huang, Zhou and Zhou, Definition 2.7](https://arxiv.org/abs/2611.01963).

## The two labels

Use the two-labeled lifts of [Huang, Zhou and Zhou, Definition 3.3](https://arxiv.org/abs/2611.01963).
A lift of an index graph $Q$ has an apex $v$ and two vertices $z_i,b_i$
per index. The neighbors of $v$ are exactly the $z_i$. For distinct
indices $i,j$, the pairs $z_i z_j$ and $z_i b_j$ are edges exactly when
$ij$ is an edge of $Q$. The pair $b_i b_j$ can be an edge only if
$ij$ is an edge of $Q$. There is no restriction on $z_i b_i$.

A model of a rooted tree uses distinct indices, with a single $z$
at the root and a $b$ at every other vertex. Its chosen vertices must
induce the specified tree. It does not use the apex. All models below
are inside a lift assumed to contain no induced $T$.

**Preparing the index graph.** For any finite graph $D$ with the
Erdős–Hajnal property we can build a graph $P(D)$ with that property,
such that in every lift of $P(D)$ there are index sets, one per vertex
of $F$, satisfying the following.

1. Each set induces $D$ in the index graph. Between sets, index edges
   are complete or absent according to $F$.
2. Across the sets of each edge of $F$, the pairs of $b$-vertices
   are either all present (red) or all absent (blue).

Here is the construction, extending the path indexing in Lemmas 3.1–3.2
of Huang, Zhou and Zhou to $F$. For $r\ge 1$ let $R_r$ be the $r$-fold
lexicographic power of $D$. Every $r$-coloring of $R_r$ has a monochromatic
induced $D$. Indeed, in $D[R_{r-1}]$ either one fiber omits a color,
when induction applies, or one can take a vertex of color one per fiber.
The case $r=1$ is immediate.

Number $F$ from $1$ to $m$. In reverse order, replace index $i$ by
a fiber $S_i=R_{r_i}$, where

```math
r_i=2^{i-1+\sum_{j=i+1}^m |S_j|}.
```

This is $P(D)$, which has the property by substitution and the hypothesis
on $F$. Process the fibers in increasing order. Color each index by
the adjacency of its $b$-vertex to the $b$-vertices of all future
fibers and to one representative $b$ of each already selected copy.
The other members of each earlier copy have the same adjacency to this
index by its earlier selection. At most $r_i$ colors are used. Select
a monochromatic copy of $D$ and continue. This proves both assertions.

## The first blue edge

Root $F$ at $p_1$. If all edges between the selected copies are red,
then the apex for $p_0$, a $z$ for $p_1$, and one $b$ for every other
vertex of $F$ induce $T$. Thus a $T$-free lift has a blue edge.
Choose one $wu$ whose nearer endpoint $w$ has minimum distance $d$ from
$p_1$, with $u$ its child. The path from $p_1$ to $w$ is red.

**Short prefix.** Suppose $d<L-1$. Then $w=p_{d+1}$ has just the
one child $u=p_{d+2}$. If the selected copy at $w$ has a model of the
path of length $d+1$ rooted at an end, assign its vertices in order
to $`w,p_d,\ldots,p_0`$. Use one $b$ at $u$ and one $z$ at each other
index on the $u$ side of $F-wu$. This induces $T$. In fact the sole
edge across the cut is from the root $z$ at $w$ to the $b$ at $u$.
Blue removes every unwanted pair between the other $b$-vertices
of the model and that $b$ at $u$. No other index on the $u$ side
is adjacent to $w$ in $F$, and each edge within that side has a
$z$ endpoint. The inequality on $d$ ensures that the entire $w$ side
of $T-wu$ is exactly the path we assigned.

**Attaching a path.** For any $1\le s\le d+1$, take one $b$ each
at $w$ and its first $s-1$ ancestors. They form an induced path by
redness and the tree structure. Given any model in the copy at $u$,
they attach an arm of length $s$ to its root. The edge $uw$ gives the
root its new neighbor. Blue excludes the other cross edges at $w$.
The remaining ancestor indices are nonadjacent to $u$ in $F$, so
there are no further cross edges. The old and new indices are disjoint.

## Iteration

Let $D_1=K_2$ and $D_{j+1}=P(D_j)$. Every $T$-free lift of $D_j$
has a model of a path of length $j$ rooted at an end for $1\le j\le L$.
For $j=1$ take a $z$ and a $b$ at distinct indices. Given the assertion
for $j<L$, prepare the selected copies of $D_j$ in a lift of $D_{j+1}$.
If $d<j$, the short-prefix argument applies using the initial $d+1$
edges of the model in the copy at $w$. This is impossible. Thus $d\ge j$.
Attach a path of length $j+1$ to a single $z$ at $u$.

Each further iteration retains all previously guaranteed models by
restriction to a selected copy. In particular, each copy still has
the path of length $L$, so the short-prefix argument excludes $d<L-1$.
Thus at each further iteration we can add **one arbitrary arm of length
at most $L$ to the same root**, keeping all earlier arms. This last
operation also works for $L=1$, when the short-prefix case is empty.

For each neighbor $a$ of $o$, let $t_a$ count the arms there. Take the
disjoint union $Q$ of one $D_{L+t_a}$ for each $a$. It has the
Erdős–Hajnal property by substitution into an independent set. A
$T$-free lift would have a model of the corresponding rooted component
of $T-o$ in each summand, starting with one $z$ and using $t_a$
attachments. The summands have no cross edges, and the common apex
sees just their roots among the chosen vertices. This induces $T$,
a contradiction. The finite construction is an existence argument.
Its very large size gives no practical numerical exponent.

## Returning to mixed blocks

For clarity, here is the transfer to the original graph, following
Lemma 3.5 of Huang, Zhou and Zhou. Let $q=|Q|$, choose an exponent
$c>0$ for $Q$, and take an integer $a\ge\max(6,2q,2+5/c)$.
Fix $0<y<1/2$ and a graph $G$ whose complement is induced-$`T`$-free.
Let $\ell\ge y^{-a}$ disjoint blocks have equal positive size $W$.
For each pair of blocks assume they are complete to each other in $G$
or every vertex has at most $y^a W$ neighbors in the other block.
We must find a set of size at least $W$ inducing maximum degree at
most $y^4$ times its size in $G$ or its complement, or a block on
which at most $y|G|$ outside vertices have degree strictly between
zero and $W/2$. Outside means outside the union of all blocks.

If the last conclusion fails, double counting gives a vertex $v$
with such degrees on more than $y\ell$ blocks. On these blocks make
an index graph with an edge for each pair that is not complete in $G$.
An induced $Q$ in it would give a lift in the complement of $G$.
First choose a neighbor $b_i$ of $v$ in $G$ in each corresponding block.
Then choose a nonneighbor $z_i$ of $v$ in $G$ in each block in turn,
avoiding the $G$-neighbors of previously chosen vertices in adjacent
index blocks. This is possible since there are more than $W/2$
candidates and at most $2(q-1)y^a W<W/2$ forbidden vertices.
All the lift requirements now hold, which is impossible.

The index graph therefore has a clique or stable set of size
$r\ge (y\ell)^c$. On the union of these $r$ blocks the relative
maximum degree in $G$ for a clique, or in its complement for a stable
set, is at most

```math
1/r+y^a \le y^{(a-1)c}+y^a \le 2y^5 \le y^4 .
```

This proves the theorem.

## Scope and comparison

The [earlier argument](README.md) handles independent nonneighbors
and identifies the centered path obstruction. Here the vertices at
distance at least two from $o$ can span many long paths.
[Nguyen, Lemmas 4.7–4.11](https://arxiv.org/abs/2610.24887) uses
pendant paths and gluing at a root for subdivided stars.
[Huang, Zhou and Zhou, Lemmas 3.1–3.5](https://arxiv.org/abs/2611.01963)
supply the two labels and the fiber selection method for paths.
The argument above uses the first missing edge anywhere in a tree
quotient to retain a previously constructed rooted model while adding
further arms. For example, one can join $o$ to three vertices and
give each of the three two arms of length ten. The tree has four
branching vertices, and the theorem gives the mixed-block condition
subject to the indicated leaf deletion hypothesis.

No general proof of generalized niceness, external review, Lean
verification, or claim of priority is included. This work does not
settle the Erdős–Hajnal conjecture even for all trees.
