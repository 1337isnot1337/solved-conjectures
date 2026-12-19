# Chvátal’s toughness conjecture: simultaneous sparse-core contraction

**Status:** exact lifting criterion and obstruction for a smallest
counterexample, conditional on local expanding pockets and a port
allocation. Not an unrestricted proof, priority claim, or independent review.

Let G consist of a skeleton S and pairwise anticomplete nonempty pockets
A_i outside S. Let B_i⊆S be the actual neighborhood of A_i in S; the
B_i may overlap, and G[S] may be arbitrarily sparse. Form J by contracting
each A_i to a distinct new vertex z_i, with neighbors B_i, and completing
each B_i to a clique. Keep real skeleton edges and do not join the z_i
to one another. The pockets considered in the lifting assertion below
are connected, so the terminology “contraction” is literal.

## Local hypothesis and exact graph reduction

Fix an integer c≥2 for the published Hamilton-connected expander theorem,
and let d=c+2. For each i fix an integer m_i≥1, write a_i=|A_i|, and put
L_i=2 ceil(log(2m_i)/log(d−1))+1. Suppose:

1. a_i≥100(d+1)m_i.
2. Every nonempty X⊆A_i∪B_i of size at most m_i has at least d|X|
   neighbors in A_i−X.
3. Every two disjoint m_i-sets in A_i∪B_i have an edge whenever at least
   one set lies entirely in A_i.
4. Pocket i can take k_i≥1 pairs, with (k_i−1)(L_i−1)≤a_i/4.

Toughness cannot decrease in J. Moreover, let C be a Hamilton cycle of J.
Each traversal b−z_i−b′ is a mandatory pair of different vertices of B_i.
Assign every nonreal skeleton edge bb′ used by C to one pocket whose
boundary contains both ends. If each pocket receives a total of at most
k_i pairs, including the mandatory pair, C lifts to a Hamilton cycle of G.
Real skeleton edges do not consume routing budget. In particular, k_i≥|B_i|
always makes the assignment possible: choose any eligible pocket for
each virtual edge, and pairs through pocket i use at most two incidences
of each vertex of B_i on the skeleton ordering obtained by suppressing
the z_i. Each pair consumes two incidences, so there are at most |B_i|
pairs. More generally, the exact allocation for a given C is a capacitated
matching of virtual edges to eligible pockets with capacity k_i−1.

Thus if a non-Hamiltonian t-tough G has such pockets with the automatic
budget, J is a smaller t-tough non-Hamiltonian graph (assume |V(J)|≥3).
In particular even *one* induced pocket with these local hypotheses and
budget k=α(G[N_G(A)]) cannot appear in an order-minimal counterexample.
This does not assume G globally joined or the skeleton complete.

## A stronger automatic budget from the real boundary independence number

The condition k_i≥|B_i| can be replaced by k_i≥α(G[B_i]); the latter
uses the original skeleton before filling any clique. Pick a Hamilton
cycle C of J minimizing its total number of nonreal skeleton edges,
orient it, and assign each such edge to any eligible pocket. For pocket
i, mark the oriented arc entering z_i and all virtual edges assigned to
i. Their starts are distinct actual vertices of B_i. They are independent
in G[B_i]. Indeed if two starts x,y are adjacent by a real edge, the
two marked arcs cannot be consecutive: arcs between starts of consecutive
marks would be a marked nonreal skeleton edge (and an arc entering z_i
cannot be followed by another marked arc starting in B_i). Thus the
marked arcs x→u and y→v have four distinct vertices. Remove them and
add xy and uv, making one Hamilton cycle by reversing one of the two
remaining segments. Here uv exists in J: if neither end is z_i it
lies in the B_i clique, and if one end is z_i the other is a boundary
vertex. This replaces at least one nonreal skeleton edge by a real
one, even in the case where the other removed edge met z_i (then uv
is incident to z_i and is not a nonreal skeleton edge). It contradicts
minimality of C. Therefore the one mandatory pair plus all assigned pairs
number at most α(G[B_i]), simultaneously for every i and for every
eligible assignment on the minimizing cycle.

For example, a boundary that misses at most δ internal neighbors
per vertex has α≤δ+1, so the required local budget is independent of
its order when δ is bounded. More generally the same independent-start
argument bounds demand even with intersecting boundary cliques and an
arbitrarily sparse skeleton. It is the *real* boundary adjacency, not
the added clique edges, that drives the switch.

## Pooling virtual visits in boundary groups

There is also an automatic pooled budget. For every distinct
inclusion-maximal actual boundary B, group all pockets with that exact
boundary. Suppose
the sum of (k_i−1) over all pockets in the group is at least α(G[B])−1
in every such group. Smaller-boundary pockets require just their one
mandatory visit. Then every Hamiltonian torso lifts.
Indeed, choose the same minimizing Hamilton cycle as above and send each
nonreal skeleton edge to any inclusion-maximal group whose B contains
its two ends. Such a group exists by eligibility and finiteness.
Temporarily assign all edges sent to a given group to one representative
pocket. The independent-start argument proves that the number sent to the
group is at most α(G[B])−1; it is not necessary that the representative
can already route these paths. Now distribute the virtual edges among
the group members using their pooled spare capacities; every assignment
within the group has the same eligibility. Together with one mandatory
visit per pocket, all local budgets hold. Thus overlapping or identical
boundaries need not each bear the worst individual budget.

## Toughness of the simultaneous torso

Take W⊆V(J) with at least two components of J−W, and delete only its
original skeleton vertices W_S from G. No two different skeleton-containing
components of J−W can be connected in G−W_S: any maximal subpath through
a pocket between surviving skeleton vertices has both ends in the same
completed B_i, so its endpoints already share a component of J−W,
regardless of whether z_i was deleted. Every surviving z_i in a
skeleton-free component is isolated in J−W and has B_i⊆W_S. Its
nonempty pocket in G−W_S contributes at least one additional component,
disjoint from all the others because pockets are pairwise anticomplete.
Therefore ω(G−W_S)≥ω(J−W), and
|W|≥|W_S|≥t·ω(J−W). The argument does not require any boundary to
be disjoint from another.

## Local spanning linkage with repeated boundary ports

Work in one pocket and suppress the subscript. The r assigned pairs have
distinct endpoints within each pair, but a boundary vertex may appear
twice in the list, even in two copies of the same pair. It never appears
more than twice. Let H be G[A∪B] with B completed to a clique; H is
m-joined by hypothesis 3 (if neither set lies entirely in A, choose a
boundary vertex from each). Put every B vertex into the working subgraph F
as an isolated vertex. This is (d,m)-extendable: for |X|≤m use
hypothesis 2, while for m<|X|≤2m joinedness and exclusion of B leave
at least a−|X|−m+1≥d|X| external neighbors in A. The latter bound follows
by choosing an m-subset of X and noting that its nonneighbors outside X
in A cannot contain m vertices.

For the first r−1 pairs apply Montgomery’s Corollary 3.12, with the
edge length L. Its size allowance is |V(F)|≤|V(H)|−10dm:
the initial |B| cancels and the added interior count is at most
(r−1)(L−1)≤a/4, leaving ample room. An endpoint in the current pair
has previous degree at most one (its total number of appearances is
at most two), hence satisfies the d/2 degree requirement. The links
have all interior vertices in still-unused A, and L≥3; therefore
they cannot use a fictitious edge whose two ends are in B. At each
stage the working subgraph stays extendable.

For the last pair x,y retain just x,y and the unused A vertices, making
an induced residual graph. Its order w≥3a/4+2. For X in that residual
of size at most 2m, the only members of the working F in X are x,y,
with degree at most one. The extendability inequality gives at least
(d−1)|X| open neighbors outside F, so removing possible members of X
leaves at least (d−2)|X|=c|X| external residual neighbors. For larger
X with |X|<w/(2c), joinedness gives at least w−|X|−m+1≥c|X|
external neighbors. The inequality follows from c≥2 and m≤w/4.
Large-set joinedness holds because w/(2c)≥m. Consequently the residual
is a c-expander. The cited theorem gives a spanning x–y path. It cannot
use the artificial edge xy, since it has x,y as its two ends and w≥3.
This fills the last pair and covers every vertex of the pocket.
The local spanning linkages share only specified boundary vertices.
Replacing all indicated segments of C in their actual cyclic order
now gives one spanning cycle of G.

## A thin-boundary spectral-style sufficient screen

For example, hypothesis 3 follows if |B|<m/2 and G[A] is
ceil(m/2)-joined: remove the boundary from a mixed m-set, retaining at
least ceil(m/2) interior vertices. A useful sufficient condition for
hypothesis 2 is that G[A] has external expansion at least 2d on sets
of size at most m, and each vertex of B has at least (2d+1)·h neighbors
in A while any A vertex has at most h boundary neighbors, for some h≥1.
For X split the two parts. If the A-part is at least as large, its
own expansion pays d|X|. Otherwise edge counting gives at least
(2d+1)|X∩B| neighbors of the B-part in A, from which deleting X∩A
still leaves at least d|X|. These are structural sufficient conditions,
not consequences of arbitrary toughness.

## When the torso theorem is already known: chordal skeletons

The same lifting proof works for a Hamilton path of J whose two specified
endpoints are in S. Each z_i is then internal, so it still requests one
pair. After orienting the path, the independent-start exchanges retain the
specified endpoints: take the prefix to x, join xy, reverse the middle
segment from y to u, join uv, then keep the suffix. Thus the independence
and pooled budgets apply unchanged.

Let S⁺ be the graph on S obtained by completing each B_i. If S⁺ is
chordal, then J is chordal: every new z_i is simplicial and the z_i
are pairwise nonadjacent. By [Kabela–Kaiser’s theorem](https://doi.org/10.1016/j.jctb.2016.07.002),
every 10-tough chordal graph is Hamilton-connected. Hence a 10-tough G
satisfying the local sparse-pocket assumptions and either automatic budget
is Hamiltonian, and has a spanning path between any prescribed distinct
skeleton vertices. This is a theorem about a generally nonchordal original
G, not a new theorem for chordal graphs. A purely combinatorial check for
S⁺ to be chordal is that all B_i are intervals in a common linear order
and each original skeleton edge either has consecutive endpoints or spans
an interval already made a clique. Then each edge xy has all intervening
vertices in a clique with x,y; the smallest vertex of any proposed induced
cycle of length at least four would have adjacent cycle neighbors. No
global joinedness condition on G is used.

## Sources and seam

[Montgomery, Spanning trees in random graphs](https://arxiv.org/abs/1810.03299),
Corollary 3.12, builds extendable prescribed-length paths.
[Draganić et al., Hamiltonicity of expanders](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/hamiltonicity-of-expanders-optimal-bounds-and-applications/EEC052A6F6EA9C20F583B6C249B1C7CE),
Theorem 7.1, gives Hamilton-connected completion.
[Spanning clique subdivisions in pseudorandom graphs](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/spanning-clique-subdivisions-in-pseudorandom-graphs/3581CE395DAD434B65BD031EB45BED18)
is a close methodological precedent for the final spanning-path fill.
This extends the single [clique-boundary compression](CLIQUE-BOUNDARY-COMPRESSION.md)
framework rather than an unrestricted cycle theorem. Finding such
pockets in every remaining tough counterexample, or handling budgets
when the torso must use many virtual edges, is the unresolved step.
