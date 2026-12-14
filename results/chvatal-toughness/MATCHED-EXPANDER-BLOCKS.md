# Chvátal’s toughness conjecture: matched expander blocks and a linear visit barrier

**Status:** a quotient packing result, a sparse-expander lifting criterion,
and an explicit obstruction to obtaining small routing budgets from
toughness alone. Not a general resolution, independently reviewed result,
or priority claim.

## A matched cut gives all parts a survivor

Let G be t-tough and partition its vertices into bags of order at least
two, with all interbag edges forming a physical matching. Its quotient
multigraph Q has bags as vertices and one edge per physical interbag
edge. For every partition of Q into p≥2 parts, the number f of quotient
edges between different parts is at least t p. Indeed those f physical
edges are a matching. A part that has no vertex outside these edges
has at least two incident crossing edges. Such parts can each be given
a distinct incident crossing edge by Hall: any subfamily has at least
half its total incidence count as distinct incident edges. Keep that
part's endpoint on its chosen edge and delete the other endpoint.
Delete one arbitrary endpoint of every unchosen crossing edge. All
parts now retain a vertex (the unassigned parts had a nonincident
vertex), but no crossing edge survives. Toughness implies f≥t p.
This is stronger than a cut bound that merely keeps one part alive.

Consequently Q contains floor(t) edge-disjoint spanning trees by
the Nash-Williams–Tutte tree-packing theorem. If t≥2, take disjoint
trees T1,T2. In T2 take the unique subset of edges whose odd vertices
are the odd-degree vertices of T1: root T2 and include the edge above
each subtree containing an odd number of specified vertices.
The union with T1 is connected and even. An Euler tour prescribes a
pairing of its distinct actual ports in each bag. There are half
its incident quotient edges in pairs, and the cyclic tour determines
exactly how their local realizations assemble.

## Positive lift with protected port expansion

Fix an integer c≥2 such that each c-expander is Hamilton-connected;
let d=c+2. For bag H of order n, fix m≥1, n≥100(d+1)m, and assume
H is m-joined. Let P be all physical ports and assume every set X of
size at most m has at least d|X| neighbors in V(H)−(X∪P).
For instance, expansion at least d+b for small sets and at most b
port neighbors per vertex imply this by counting incidences. If the
Euler tour asks for r≥1 pairs and
2r+(r−1)(L−1)≤n/4, where L=2 ceil(log(2m)/log(d−1))+1,
the entire bag admits a spanning disjoint realization of those
specified pairs. This condition can be checked on the chosen tree pack
or against the whole physical boundary degree.

For completeness, initialize the edgeless working subgraph on just
the used 2r ports. The small-set expansion condition suffices for
(d,m)-extendability up to m. For m<|X|≤2m, joinedness supplies at
least n−|X|−m+1 external neighbors, leaving at least d|X| after
subtracting the 2r reserved ports. Use Montgomery's length-L lemma
for the first r−1 pairs; the total working subgraph has at most n/4 vertices and therefore permits |F|≤n−10dm
throughout. The last two endpoints remain degree zero in F.
The unused graph plus those two endpoints has order w≥3n/4, and
extendability gives at least (d−2)|X| external neighbors for |X|≤2m.
Above 2m and below w/(2c), joinedness gives at least w−|X|−m+1≥c|X|;
the large-set joinedness condition follows from w/(2c)≥m.
The Hamilton-connected expander theorem fills the final path.
Unused ports have not been removed from this spanning construction.
Lift every local path along the Euler tour to obtain one Hamilton cycle.
A graph with one bag can simply use a spanning cycle of its expander.

## Why toughness cannot force a sublinear port demand

For every fixed real t>0 and expansion parameter C, there are
Hamiltonian t-tough graphs with bounded degree (depending on t,C)
whose bags are C-expanders, interbag edges form a matching, every
vertex in the central bag sees at most two port vertices, and
**every** Hamilton cycle needs Θ(n) visits to a particular n-vertex
bag. Thus even an optimum choice of tour cannot guarantee the
arbitrary-pair routing budget of order n/log n from these
hypotheses. The matching can actually be routed by a favorable
ordering; the example does not contradict Hamiltonicity.

Take a central bounded-degree expander H0 of order n and toughness
at least 4t, high enough expansion that it has a Hamilton cycle;
take q leaf bags each a bounded-size expander of the same toughness
and Hamilton-connected. The existence of these in a uniform bounded
degree range follows from random-regular spectral estimates and
Brouwer's spectral toughness lower bound as in
[the earlier high-girth proof](https://github.com/1337isnot1337/solved-conjectures/blob/e53cceaa25363f4c68d39fa2b7c3d88078edc632/research/chvatal-toughness/HIGH-GIRTH-BARRIER.md). Choose
w≥max(2,ceil(4t)), and let q=floor(n/(8w(1+D²))) for central
degree D. Attach each leaf by a separate matching bundle of w edges
to the center, using no cross edges between leaves. There is space
to choose central ports as follows. On a fixed Hamilton cycle of
H0 greedily choose q edges so their endpoint pairs are mutually
at distance at least three (between different pairs). Each edge
excludes at most 4(1+D²) cycle edges: a radius-two ball has at most
1+D² vertices and every vertex lies on two cycle edges. Then choose
(w−2)q extra individual ports, each at distance at least three from
all previous chosen vertices. Every chosen vertex excludes at most
1+D² candidates, so the total wq(1+D²)≤n/8 leaves room. No vertex
can be adjacent to two different port clusters, and each cluster
contains at most two ports. Give each leaf one designated adjacent
central pair among its w neighbors, with two distinct designated
leaf ends. Its Hamilton path between those ends replaces the
corresponding edge of the center's Hamilton cycle. This makes a
Hamilton cycle through all bags.

To check toughness, for any vertex deletion U let c_i be the
components remaining inside bag i, and let ell be the number of
bundles with no surviving cross edge. A matching bundle is lost
only by deleting at least one endpoint from each of its w edges;
all bundles have disjoint endpoints, giving ell≤|U|/w. Artificially
connect each surviving bag using at most (c_i−1)_+ edges. The
resulting components correspond to the surviving quotient star
(with isolated empty bags omitted), which has at most 1+ell
components. Thus
ω(G−U)≤1+ell+sum_i(c_i−1)_+≤1+|U|(1/w+1/(4t)).
For c_i≥2 the local toughness paid its summand; c_i≤1 contributes
zero. If ω(G−U)≥2, use ω(G−U)−1≥ω(G−U)/2 and w≥4t to get
|U|≥t·ω(G−U). Finally, each of the q leaf cuts has at least two
crossing edges in every Hamilton cycle. Since all are central-to-leaf
and there are no other bags, every cycle has at least q and at most
wq/2 traversals through the central bag, a linear demand. The
proof distinguishes forced visit count from an unavoidable bad
pairing; the latter is not claimed.

Sources: Nash-Williams–Tutte (spanning-tree packing);
[Montgomery, Spanning trees in random graphs](https://arxiv.org/abs/1810.03299),
Corollary 3.12; and [Draganić et al., Hamiltonicity of expanders](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/hamiltonicity-of-expanders-optimal-bounds-and-applications/EEC052A6F6EA9C20F583B6C249B1C7CE),
Theorem 7.1. Compare [simultaneous sparse cores](SIMULTANEOUS-SPARSE-CORES.md)
and the [arbitrary pairing barrier](PAIR-BUDGET-BARRIER.md).

## Bounded cross degree: repair a cut without losing whole parts

For a more general physical cross graph of maximum degree h≥1, let
each bag have at least L≥2h vertices. Set
β=1+(h−1)/(L−2h+1).
For every p-part quotient partition (p≥2), the crossing physical
graph F has minimum vertex cover at least t p/β. Let C be such a
cover. A good part has at least 2h vertices outside C; only permit
those survivor vertices as its witness list. At a bad part allow all
its vertices. There are at most |C|/(L−2h+1) bad parts, since each
contains that many vertices of C. Apply [Haxell's independent
transversal theorem](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/note-on-vertex-list-colouring/2F2F2C4BC14A83D33FF68097D6F8F16A)
to the crossing graph on these lists, each of size at least 2h
and maximum degree at most h. Its transversal W has one witness in
every part with no crossing edge between witnesses.

Replace C by (C−W)∪(N_F(W)−C). This still covers all crossing edges,
since an edge formerly covered only by a restored witness has its
other endpoint either kept in the cover or newly deleted. The new
cover misses every witness. Only witnesses in C may add newly
deleted neighbors: C's complement was independent. The cost
increase is at most h−1 for each such witness, hence the new cover
has size at most β|C|. All p parts survive, so toughness proves the
claim. The elementary matching argument above is the sharp zero-cost
repair when h=1.

For h=2 this improves extraction of actual disjoint port trees even
for *nonbipartite* cross graphs. If t≥4β, there are two quotient
spanning trees whose combined physical edges form a matching.
Here is the topological accounting. On any selected set F′ of
physical candidate edges of cross degree at most two, let D be
any subgraph of their line conflict graph. Then the independence
complex has homological connectivity η at least τ_vc(F′)/2,
where τ_vc denotes minimum physical vertex cover. In a Meshulam
explosion around a conflict of physical edges ab,bc, every removed
physical edge meets a or c: b has no third candidate edge. Thus
the cover number drops by at most two. Conflict deletion changes
no candidate cover, and the usual deletion/explosion induction
proves the bound; an edgeless conflict graph is the acyclic base case,
apart from the empty ground set with cover zero.

For clarity, let M be the union of two graphic matroids on all
quotient edges E. It has rank 2(k−1) for k bags, by the cover bound
and Nash-Williams–Tutte. For any F′⊆E choose a partition attaining
the graphic-union rank formula for E−F′: if it has p parts and x
crossing edges in E−F′, the deficiency is 2(p−1)−x.
For p=1 the deficiency is zero. Otherwise add one endpoint of
each of these x edges to a cover of F′ and use the repaired-cut
bound to obtain τ_vc(F′)≥4p−x. Then η≥2p−x/2, at least the
required deficiency, and [Aharoni–Berger](https://doi.org/10.1090/S0002-9947-06-03833-5)
(the homological form of Theorem 4.5) selects the desired physically
independent matroid base. Its Euler tour can be lifted by the same
local expander routing test, with P the set of touching vertices
regardless of how many unused candidate cross edges they have.
For h≥3 the same repair can instead be combined with the earlier
cover-loss-three estimate in [topological quotients](https://github.com/1337isnot1337/solved-conjectures/blob/ff740103836df93b39d7b3c54622dccf0241adc6/research/chvatal-toughness/TOPOLOGICAL-QUOTIENT.md),
giving extraction at t≥6β. These are conditional sufficient bounds,
not claims of sharpness for h≥2.
