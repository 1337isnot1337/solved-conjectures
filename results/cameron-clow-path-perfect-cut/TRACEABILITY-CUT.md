# A cut criterion for traceability in the last forbidden class

**Theorem.** Let $G$ be a finite nonempty vertex-critical graph
with no induced $`P_3+3P_1`$. It has a spanning path if and only if

```math
c(G-S)\le |S|+1
\quad\text{for every } S\subseteq V(G).
```

Here $c$ counts connected components. In fact, when
$`\alpha(G)\ge5`$, choose **any** maximum independent set $I$.
Let $R$ consist of the vertices with at least two neighbors in $I$.
A spanning path exists if and only if $`|R|\ge |I|-1`$.

This resolves the path-construction part of
[the remaining case](PATH-THREE-THREE-ISOLATES.md) of
[Cameron and Clow's question](https://arxiv.org/pdf/2506.19100v1#page=3).
Whether the inequality always holds is still open here. See
[the matching obstruction](OMISSION-FOREST.md) and [#1794](https://github.com/1337isnot1337/solved-conjectures/issues/1794).

## Background and method

[Hui Liu and Yingzhi Tian, Theorem 1.1](https://arxiv.org/pdf/2608.13963v1#page=4)
prove Hamiltonicity for 1-tough, $2k$-connected
$`(P_3+kP_1)`$-free graphs. Adding a universal vertex converts
the cut condition above to 1-toughness, but does not supply
the six-connectivity needed when $k=3$. We adapt their successor
and clique-segment argument. The new steps include choosing
a path through all cliques with two outside neighbors, using the
omitted component as an extra independent vertex, and dealing
with four contacts by using predecessors as well as successors.

Deleting vertices from a spanning path proves the necessary cut
condition. If the independence number is at most four, the
[existing deduction](https://github.com/1337isnot1337/solved-conjectures/blob/0539744d6fe7642ede2aa08a14ea0748c34bf455/research/cameron-clow-independence-four-path-perfect/PROOF.md)
using [Jedličková and Kratochvíl, Theorem 3.7(d)](https://arxiv.org/html/2403.03668v1#S3.SS3)
already gives a spanning path. Critical graphs of chromatic number
at most three are single vertices, single edges or odd cycles,
since every nonbipartite graph contains an odd cycle. We may assume
$`s=\alpha(G)\ge5`$ and $`K=\chi(G)-1\ge3`$.

The graph is connected and has no separating clique, since
$K$-colorings of proper pieces can be made to agree on a common
clique by permuting colors. Thus it is 2-connected. Also every
vertex has degree at least $K$, by coloring after its deletion,
and every clique has order at most $K$.

For any inclusion-maximal independent set of size at least five,
the [branch decomposition](PATH-THREE-THREE-ISOLATES.md) applies.
The remaining vertices with only one neighbor in the set join
that neighbor in a clique branch. The branches are mutually
anticomplete. Every other vertex is a connector complete to
all but at most two whole branches. The proof uses only maximality
and the size lower bound. In particular $G-R$ has $s$ components.

## A path meeting every clique with two outside neighbors

Suppose $`n=|R|\ge s-1`$, where $R$ comes from the chosen maximum
set $I$. Consider a nonempty clique $D$ with exactly two vertices
outside it adjacent to it, meaning $`|N_G(D)|=2`$ for the open
external neighborhood. Every such $D$ has at least $K-1$ vertices
by minimum degree. Every member has a neighbor outside $D$ since
$`|D|\le K`$. Thus at most two members of $I$ lie in
$`D\cup N_G(D)`$. If $I$ meets $D$, its representative forbids
at least one of the two outside neighbors. If it does not meet
$D$, only those two neighbors are available. Every vertex of
$D$ is consequently in a branch, since a connector has at least
$`s-2\ge3`$ neighbors in $I$. The clique $D$ lies in a single
branch.

Within each branch containing any such clique there is a vertex
common to all of them. Only a branch of order $K$ containing
two distinct eligible cliques of order $K-1$ needs consideration.
Suppose the branch is $B$ and the cliques omit $x$ and $y$
respectively. Each member of $`B\setminus\{x\}`$ sees both $x$
and one fixed outside vertex $v$ by minimum degree and the two
outside neighbors condition. The second clique must have the same
outside vertex since the cliques intersect and any common vertex
has just that one neighbor outside $B$. Now $v$ sees all of $B$,
impossible.

There are at most three branches containing such cliques. Each
requires at least $n-2$ exceptional connectors. Four would give
$`4(n-2)\le2n`$, so $n=4$ and $s=5$. All eight omissions
are then accounted for. For one selected $D$ per such branch
the two remaining connectors are complete to $D$ and hence
are its entire outside neighborhood. Thus $D$ is the whole
branch and has order $K-1$, since a complete neighbor excludes
order $K$. Put one edge on $R$ between these two connectors
for each of the four branches. Every connector has degree
two in this multigraph. In a $K$-coloring each edge requires
the same color on its ends because of its common clique of
order $K-1$. Delete one of the four branches and take a
$K$-coloring. The other edges still force equality on the
deleted edge by the rest of its cycle, including the case of
parallel edges. The deleted branch can be colored with the
other $K-1$ colors, contradicting criticality.

Select one common vertex per affected branch. A path through at
most three prescribed vertices exists in a 2-connected graph.
Two lie on a common cycle, and if the third is outside, take
a path from it to the cycle stopping at first contact and
continue around the cycle. Thus there is a path of $G$ meeting
every clique $D$ under consideration.

## Contacts on a cycle

Add a universal vertex $u$, obtaining $H$. The forbidden induced
graph has no universal vertex, so the exclusion persists.
Close the chosen path through $u$, extending a trivial path
first if needed. Choose a cycle $C$ of $H$ with the largest
number of vertices subject to containing all the selected
vertices and $u$. Every subsequent contradiction uses a cycle
containing **all** of $C$ and at least one new vertex.

Suppose $D$ is a component of $H-V(C)$. Orient $C$. Its vertices
adjacent to $D$, called contacts, are $a_0=u,a_1,\ldots,a_{h-1}$
in order. Put $`x_i=a_i^+`$ and $`y_i=a_i^-`$ for the successor
and predecessor. Use $X$ and $Y$ for the sets of these vertices.
Two distinct contacts can be joined through $D$ by a path
with at least one internal vertex, all internal vertices in $D$.

Consecutive contacts are impossible by inserting such a path.
The set $X$ is independent. An edge between $x_i$ and $x_j$
would allow the path through $D$ from $a_i$ to $a_j$, then
the reverse arc to $x_i$, the new edge to $x_j$ and the forward
arc to $a_i$. The same argument gives independence of $Y$.
Both sets are anticomplete to $D$. Since $G$ is 2-connected,
$h\ge3$. If $h=3$, then $D$ is a clique, since an induced
three-vertex path there together with $X$ is forbidden.
It has just two outside neighbors in $G$, contradicting our
choice of vertices on $C$. Hence $h\ge4$.

Extend $X$ together with one vertex of $D$ to a maximal
independent set of $H$. Use the branch decomposition for
this set of size at least five. Every contact has at least
$h-2$ neighbors in $X$, since the contact with a neighbor in
$D$ and its own successor forms an induced three-vertex path
and three missed members of $X$ would give the isolates.
Thus every contact is a connector. Every connector on $C$
which is not a contact misses the branch containing the
chosen vertex of $D$ at least at that vertex. It is therefore
complete to all but at most one of the other branches, and
sees at least $h-1$ members of $X$.

There is no connector outside $C$. Such a vertex would see
at least $h-2\ge2$ members of $X$, hence lie in a different
outside component from $D$. The same cycle construction as
for independence of $X$ works with the edge between successors
replaced by a two-edge path through that vertex.

## The four-contact case and alternation

We use one crossing observation from the longest-cycle method.
For consecutive vertices $v,w$ of $C$, read the members of $X$
in order starting at $w$. There cannot be two distinct members
$x_i,x_j$ in that order such that $v$ sees $x_i$ and $w$ sees
$x_j$ when $v,w$ are connectors. Indeed, take $a_i$ through
$D$ to $a_j$, go backward to $x_i$, jump to $v$, go backward
to $x_j$, and jump to $w$. The forward arc from $w$ to $a_i$
completes a longer cycle, allowing $w=a_i$. In particular,
consecutive connectors cannot have two common neighbors in $X$.

Two consecutive noncontact connectors would have at least
$`2(h-1)-h=h-2\ge2`$ such common neighbors. A contact is
followed by a branch vertex. It remains to exclude a connector
$y_i$ immediately before a contact. First $y_0$ cannot be a
connector since $u$ sees all of $X$. If some $y_i$ is a
connector, it misses $x_i$ by the crossing observation, since
$a_i$ has another neighbor in $X$. It also misses $D$, so
it is complete to every branch except possibly those of $D$
and $x_i$.

All members of $Y$ are anticomplete to $D$, and any branch
vertex among them belongs to a branch different from that
of $D$. By independence of $Y$, every such branch vertex
must lie in the branch of $x_i$. That branch is a clique, so
$y_0$ is the only branch vertex in $Y$. Applying the same
argument to any second connector $y_j$ in $Y$ would put
$y_0$ in the distinct branch of $x_j$, impossible. This proves
that all predecessors are branch vertices.

Consequently $C$ alternates between individual connectors and
nonempty segments of branch vertices. Each segment lies in
one branch.

## A branch cannot occur twice

Suppose two distinct segments in the same branch end at $v,w$
and are followed by connectors $c,d$ respectively. Replace the
two edges $vc,wd$ by the edge $vw$. This gives a path $P$ on
all vertices of $C$ from $c$ forward to $w$, then to $v$ and
backward to $d$. At most one of $c,d$ is a contact because
their predecessors would otherwise be adjacent members of $Y$.

If $c$ is a contact and $d$ is not, consider the predecessors
on $P$ of the other $h-1$ contacts. They are distinct and
each is in $X$ or $Y$. At most two can belong to the same
branch since both sets are independent. Hence they occupy
at least two branches, all different from the branch of $D$.
As $d$ misses at most one of these branches, it sees the
predecessor $z$ of some other contact $a$. Travel from $c$
through $D$ to $a$, forward on $P$ to $d$, across to $z$
and backward to $c$. This is a forbidden extension. The
case with $d$ the contact follows by exchanging the segments.

If neither is a contact, $c,d$ have at least $h-2\ge2$ common
neighbors in $X$. Choose two of them, called $x_i,x_j$ with
$a_i$ earlier than $a_j$ on $P$. Cut the two original edges
$a_ix_i$ and $a_jx_j$ in $P$. The order on $P$ is one of

```math
(a_i,x_i,a_j,x_j),\qquad
(x_i,a_i,x_j,a_j),\qquad
(a_i,x_i,x_j,a_j).
```

The fourth order is excluded because the forward portion
comes before the backward portion. In each listed order the
three pieces have respective pairs of endpoints

```math
\begin{aligned}
&(c,a_i),\ (x_i,a_j),\ (x_j,d),
\\&(c,x_i),\ (a_i,x_j),\ (a_j,d),
\\&(c,a_i),\ (x_i,x_j),\ (a_j,d).
\end{aligned}
```

In every row, joining $a_i$ to $a_j$ through $D$, $c$ to $x_j$
and $d$ to $x_i$ gives a single longer cycle. Thus no branch
occurs twice.

## The resulting cut is canonical

Write $M$ for the connectors in $H$. We have proved that all
are on $C$, that there are $|M|$ mutually distinct branches
represented by the segments, and that $D$ is in a further
branch. Indeed, $D$ consists of branch vertices and no branch
vertex on the cycle can touch $D$, since it would be a contact.
Thus $G$ has a connector cut $`S=M\setminus\{u\}`$
leaving $`t\ge |S|+2`$ clique branches. This contradicts the
cut condition whenever it holds.

It also contradicts our assumption about the *original*
maximum independent set $I$. An independent set meeting $S$
uses at most two branch vertices, since a connector has at most
two incomplete branches. It has size at most $`|S|+2\le t`$.
Equality at $t$ would require all of $S$ and a branch vertex
with no neighbor in $S$. Such a vertex would have degree at
most $K-1$ inside a clique of order at most $K$, contradicting
minimum degree. Hence every maximum independent set consists
of one representative of every branch. Its connector set is
exactly $S$, because each connector sees at least $t-2$
representatives. In particular $`n=|S|\le s-2`$, contrary
to $n\ge s-1$. This finishes both equivalences.

## Consequence at bounded chromatic number

Combining this equivalence with the
[ten-color bound](TEN-COLORS.md) yields a
spanning path in every vertex-critical graph of this class
of chromatic number at most ten. Taking a smallest induced
subgraph of full chromatic number gives path-perfectness for
all graphs of the class in that range.
