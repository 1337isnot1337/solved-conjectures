# Distinct contacts in the two remaining components

We use the hypotheses and results of **Deleting the six ends of a
failed matching** in the investigation of
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Thus $K$ is a minimum-order failure of the matching assertion, the
marks are $e,f,g$, and deleting their endpoints leaves two components
$U,V$. Each deleted vertex has one neighbour in each component.
Call these contacts $E_0,E_1,F_0,F_1,G_0,G_1$ in both components,
with the two indices referring to the two ends of the indicated mark.

**Theorem.** The six contacts in each component are distinct. In each
component the twelve possible endpoint pairs using different letters
include either five or six pairs admitting a dominating path.
At least two of the three pairs of letters give a perfect matching
between their contacts.

All paths and systems of disjoint paths in a piece must dominate
it, meaning that the vertices used meet every edge. A one-vertex
path may connect two contacts at the same vertex. The preceding
proof gives the following rules, also after permuting letters.

1. Paths joining an $F$ contact to a $G$ contact are possible for
   a nonempty subset of a two-by-two matching. In particular a fixed
   $F$ contact can reach at most one $G$ contact.
2. If $F_i,G_j$ can be paired separately to the $E$ contacts in
   $U$ by two disjoint paths, $V$ cannot join $F_{1-i},G_{1-j}$
   by a path.

## A choice between two contacts

In either component take $F_i,G_j$ at distinct vertices. Some path
joins one of them to one of the two $E$ contacts, provided the
component has order at least six. To see this, use the six-contact
observation in the preceding proof, adding $X$ on $F_i,G_j$ and
$Y$ on the two $E$ contacts. The two remaining contacts are
$F_{1-i},G_{1-j}$. When they are distinct the same argument
gives a path between $X,Y$ by condition 2, after contracting any
exceptional triangles. We check the change of grouping here.

In a triangle at $X$ neither of its old vertices has an additional
contact from the remaining pair. Otherwise two adjacent vertices
are the contacts of one mark and one of those vertices also meets
another marked endpoint. This contradicts the square lemma of the
one-missed-edge proof. The same exclusion holds at $Y$. The other
boundary calculations used there depend only on the terminal
pair being distinct and on each of the added vertices having two
distinct neighbours. Deleting the added endpoints from the path
proves the assertion.

If the remaining contacts coincide at $w$, then $w$ has just one
neighbour in the component. Delete $w$ and take its remaining
neighbour as a fifth contact. The piece has boundary five and order
at least five. Its five contacts are distinct by the unmarked-set
bound. Add a vertex at the two $E$ contacts and apply condition 2
to join $F_i$ to that vertex through the fifth contact. This covers
the edge at $w$ when $w$ is left out.

## Excluding a repeated contact in a large component

If some contacts coincide in $U$, they are from different marks by
triangle-freeness. Say $F_0,G_0$ coincide at $x$. Their contacts
in $V$ are distinct since otherwise there is an unmarked square
through the two corresponding deleted vertices. Suppose $U$ has
at least six vertices. Delete its leaf $x$ to leave an unmarked
piece of boundary five and order at least five. The contacts left
are $F_1,G_1,E_0,E_1$ and the neighbour $z$ of $x$.

For each $i$, pair $F_1,E_i$ separately to $z,G_1$ using the
five-contact observation in the preceding proof. Extending at $z$
to $x$ pairs $F_1,E_i$ separately to $G_0,G_1$ in $U$.
Consequently no path in $V$ joins $F_0$ to either $E$ contact.
Likewise $G_0$ cannot join either $E$ contact. This contradicts
the choice just proved if $V$ has order at least six.

If $V$ has order four it is a tree since its boundary is six.
A claw allows a path between the contacts on any two different
leaves, so for some two letters it has at least three possible
pairs, contrary to rule 1. In a four-vertex path each end
has contacts of two different marks. The adjacent internal vertex
must have the third mark as its contact, by the square lemma.
For any fixed contact, a path to some contact of either of the
other letters exists. The far end and its neighbour together carry all three letters.
A path from the given vertex to either of those two vertices
dominates the four-vertex path. This again
excludes the two missing $F_0$ to $E$ pairs in $V$.

## The component of order four

It remains to exclude a four-vertex path $U$. Write its vertices in
order as $x,u,v,y$. We have excluded the claw. Choose names so
that $x$ carries $F_0,G_0$ and $u$ carries $E_0$. If $v$ carries
$E_1$, then $y$ carries $F_1,G_1$. In this case $F_1,E_i$ can
be paired separately to $G_0,G_1$ for either $i$. Use the path
from $x$ to the $E_i$ vertex and the singleton at $y$. The
same holds with $F,G$ interchanged. Hence $V$ admits no path
from $F_0$ or $G_0$ to either $E$ contact. This is impossible by
the previous arguments.

Otherwise we may take $v$ to carry $F_1$ and $y$ to carry $E_1,G_1$.
The pairs $F_0,G_1$ and $F_1,G_1$ can each be joined separately
to the $E$ contacts using the singleton at $y$ and respectively
$xu$ and $vu$. For $F_1,G_0$ use $vy,xu$. Thus $V$ allows only
$F_1,G_1$ between $F$ and $G$. By reversing the path it allows
only $E_0,G_0$ between $E$ and $G$. This rules out order four
for $V$ by the tree observation. At larger order $V$ has distinct
contacts by the result for large components. Apply the choice
between two contacts in $V$ to $F_0,E_1$ and the two $G$
contacts. Neither can reach a $G$ contact, a contradiction.
This proves distinctness.

## A further count

In either component form a graph on the six contacts by putting in
an edge for each pair that cannot be joined by a dominating path.
This graph contains no four-cycle. In fact we can attach $X,Y$ at
any two disjoint pairs and join $X$ to $Y$ using condition 2 as
above. The six contacts are now distinct, so a remaining terminal
cannot be inside either exceptional triangle.

A graph of order six without a four-cycle has at most seven edges.
For degree four or five, the neighbours of a vertex of that degree
induce at most a matching, and a remaining vertex can have at most
one neighbour among them. This gives the bound. If the maximum
degree is at most three and there are at least eight edges, there
are at least four vertices of degree three. Each has a neighbour
of degree at most two, since the six other neighbours counted from
its three neighbours would have to be distinct to avoid a four-cycle.
This forces exactly four vertices of degree three and two of degree
two. The degree-three vertices must then induce a four-cycle,
again impossible.

Consequently at least eight of the fifteen pairs of contacts admit
a dominating path. At least five join contacts with different letters.
By rule 1 there are at most six and each pair of letters contributes
at most two, proving the count.
