# Minimum degrees and four-vertex paths in edge reconstruction

[ProofAtlas 407](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-edge-reconstruction-conjecture)
in the 13 December 2026 importance ranking, v36 correction 5.
[Issue and literature screen](https://github.com/1337isnot1337/solved-conjectures/issues/2444).

Harary asks whether a finite simple undirected graph with at least
four edges is determined up to isomorphism by its multiset of single
edge deletions. All vertices remain in each card. See
[Calle and Gould, §1](https://arxiv.org/html/2402.14986v2).
The [linear-density manuscript of Google Research](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/edge_reconstruction)
states a theorem for at least $1000n$ edges on $n$ vertices. The problem includes
sparser graphs.

**Lean status:** partial. [`EdgeReconstructionMinDegree.lean`](../../lean/Conjectures/EdgeReconstructionMinDegree.lean) proves the minimum-degree layers and the four-vertex path conditions, including the stripping of isolated vertices. The spectral conditions are not formalized. See the [formalization scope](FORMALIZATION.md). Written partial results. The conjecture remains open.

## The two lowest degree layers

Suppose nonisomorphic $G,H$ have the same edge deck.
Strip their original isolates. Write $d$ for their common minimum
degree and, in either graph, let $L$ be the vertices of degree $d$.
Then

1. $L$ is independent. Each vertex outside $L$ retains degree at least
   $d$ on deletion of all of $L$.
2. If two vertices of degree $d$ in the remainder are adjacent,
   at least one had exactly one neighbor in $L$.
3. If both had exactly one such neighbor, the two neighbors are distinct.
   The resulting four vertices induce a path. Hold the rest of the
   graph fixed, including every edge leaving those four vertices.
   **All twelve orders of the undirected path must then occur** among
   labelled copies of $G$ and $H$. An even permutation of the path order
   keeps the isomorphism type, and an odd one exchanges it.
   In particular, the two graphs have equal automorphism group orders.

The last conclusion prohibits such a path whenever an odd permutation
of its four places extends to an automorphism of the graph with just
the three path edges erased. This includes equality of the external
neighbor sets of any two path vertices. The argument does not require
a labelling of the original deck.

Write $K$ for the graph induced outside $L$, $T$ for its degree-$`d`$ vertices
and $W$ for the rest of $K$. The next results apply to a hypothetical
pair as above, with these sets recomputed in each graph.

* If either $T$ contains an edge, the [five-vertex cancellation](REDUCTION.md) forces a path as in part 3 in both types. In fact an edge of $T$ with one low neighbor at one end and multiple low neighbors at the other must have a shared low neighbor, with exactly two low neighbors at the multiple end.
* After erasing the three path edges, the [Laplacian of the remaining graph](RESOLVENT.md) has at least two distinct eigenvalues of multiplicity at least three. More precisely each spectral projection has scalar compression to the three-dimensional space of differences on the four vertices.
* If there are edges from $L$ to $W$, the [common marked graph](CORE.md) has symmetries constrained by the number and multiplicities of those attachments.
* If there are no such edges **and** a second layer contains an edge, the [private-neighbor analysis](SLOTS.md) restricts the exterior of the alternating path.

These are separate necessary conditions. They leave open, in particular, the case of independent second layers without edges from $L$ to $W$. See the [review and scope correction](AUDIT.md).

## Conventions and degree information

The number of edges $m$ is the number of cards, and their order gives
the original vertex count. If one graph is a star with possible
isolates, then all its cards have that form. Every pair of edges in
the other graph occurs together on a card and must intersect. Four
or more pairwise intersecting distinct edges have a common endpoint,
since three with no common endpoint form a triangle and no fourth
can meet all three. This would give isomorphic graphs.

Otherwise the maximum degree is at most $m-1$. For $2\le j\le m-1$
sum the counts of $j$-edge stars over the cards, counting ordinary
subgraphs. Divide by $m-j$ to obtain
$`\sum_v\binom{\deg(v)}j`$. The moments of orders zero and one are
the vertex count and $2m$. Triangular inversion gives the entire
degree histogram. Removing exactly its number of original isolates
from every card gives the edge deck of the graph stripped of those
isolates, including any new isolates the deletion created.

In a fixed labelled card, the two endpoint degrees before deletion
are determined as a multiset. Indeed the difference between the
card and original counts of vertices of degree at most $k$ counts
the endpoints of original degree $k+1$. Any completion to the other
isomorphism type must therefore use the same pair of current degrees.

## The first layer

Deleting an edge within $L$ would force the two vertices of degree
$d-1$ to be joined in every completion. This proves independence.
We prove simultaneously in both types that a vertex of degree $d+t$
has at most $t$ neighbors in $L$, for all $t\ge1$.

Suppose $y$ of degree $d+1$ has two minimum neighbors $x,z$.
After deleting $xy$ the other type must join $x$ to a current
degree-$`d`$ vertex different from $y$. Since $yz$ survives,
independence in the other type forces that vertex to be $z$.
Deleting $yz$ instead forces the analogous replacement by $xz$.
Both replacements thus have the other type. But in the first
replacement $z$ has minimum neighbors $x,y$. Deleting $zy$ there
forces the opposite type to be the second replacement, a contradiction.

Suppose now $t\ge2$, and $y$ of degree $d+t$ has at least $t+1$
minimum neighbors. Delete the edge from one of them, $x$, to $y$.
The other type must join $x$ to a different vertex of current degree
$d+t-1>d$. Hence the remaining minimum neighbors of $y$ are still
minimum and $y$ now has degree $d+t-1$. This contradicts the result
for $t-1$ and proves part 1.

## An edge in the second layer

Let $b,c$ be adjacent vertices of residual degree $d$, and put
$s_v=|N(v)\cap L|$ for $v=b,c$. Both numbers are positive.
If both are at least two, deleting $bc$ leaves the minimum set
unchanged in every completion. Each of $b,c$ would have residual
degree only $d-1$ unless it receives the new edge. The only possible
completion is the original, proving part 2.

Now let $s_b=s_c=1$. If the two low neighbors coincide at $a$,
deleting $bc$ leaves $ab,ac$ among vertices of current degree $d$.
Independence forces a completing pair that meets both edges.
Besides $bc$ this would require promoting $a$. Since both $ab$ and
$ac$ are already edges, $b,c$ would both remain minimum, giving a
vertex of degree $d+1$ with two minimum neighbors in contradiction
to part 1. Thus the neighbors are distinct, say $a,e$.
The four vertices induce the path $abce$ and each has exactly
$d-1$ external neighbors. All their external neighbors have degree
strictly greater than $d$.

## The signed equation on paths

On the common labelled vertex set put $f(X)=|\mathrm{Aut}(G)|$ for a
copy of $G$, $f(X)=-|\mathrm{Aut}(H)|$ for a copy of $H$, and zero
otherwise, using the stripped types. For every labelled card $C$,
```math
 \sum_{uv\notin E(C)} f(C+uv)=0
```
where pairs are unordered and distinct. For each type the unsigned sum
counts isomorphisms from its edge deletions to $C$. This is the
multiplicity of the card times $|\mathrm{Aut}(C)|$, the same for both.

Write $F(abce)$ for $f$ of a path order with the exterior fixed.
Reversal preserves $F$. Whenever $F(abce)$ is nonzero, delete $ab$.
The completion must join $a$ to a current degree-$`d`$ vertex. If it
does not restore $ab$, then $b$ is minimum, and $c$ would have
two minimum neighbors unless $e$ is promoted. No external neighbor
of $c$ is minimum. The signed equation therefore gives
```math
 F(bcea)=-F(abce).
```
This also holds on a zero orbit, since a nonzero value at any rotation
forces all four. In particular both signs occur with the same magnitude.

Delete the middle edge of a supported order. Both added endpoints
must have current degree $d$. One must meet $ab$ and the other $ce$
by independence. The signed equation is exactly
```math
 F(abce)+F(bace)+F(abec)+F(baec)=0.
```
Reversal and two rotations identify the first and last values and
also the middle two. Thus $F(bace)=-F(abce)$. This transposition
and rotation generate all permutations of the four positions.
Each step preserves nonvanishing and changes sign. Reversal is even.
This proves part 3, including the split into six orders of each type.
