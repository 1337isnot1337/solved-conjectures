# Chvátal’s toughness conjecture: shared ports beyond a clique

**Status:** conditional lifting theorem and tight-degree obstruction
structure for a dense separator. Not a resolution. Direct written
self-audit; no independent review or priority claim.

Let S have size s and suppose each vertex misses at most d other vertices
of S, where d≥0. The remaining vertices are supplied as r≥1 prescribed
disjoint paths, which must be retained. Put q=s−r and assume q>4d.
If the oriented entrances have a matching into S and each oriented exit
has at least r+d+1 neighbors in S, there is a spanning cycle using the
paths in their chosen orientations. No assumption on edges between
different paths is used. At d=0 this is the earlier
[fixed-orientation lift](CLIQUE-PORT-SLACK.md).

## Cycle-cover argument

Represent each path as an oriented symbol, and each member of S as an
individual symbol. Incoming and outgoing arcs of a path symbol use actual
entrance and exit edges. Direct arcs between distinct S symbols use actual
edges; temporarily permit each S symbol to use a loop.

Initialize a cycle cover. The entrance matching gives distinct incoming
S symbols. Each exit has at least r neighbors, so Hall independently
assigns distinct outgoing S symbols. Left over are q S sources and q S
targets. In the bipartite graph of legal direct arcs between these two
sets (including same-vertex diagonal pairs), every row and column has
degree at least q−d>q/2. Thus a matching joins all leftovers: any
nonempty set of at most q/2 rows has more than q/2 neighbors, while all
columns meet every larger set of rows. This cover has exactly q direct
arcs.

In a minimum-cycle cover, all direct arcs lie on one cycle. Indeed for
a particular direct arc a→b, at most d of the other direct arcs c→e
have a→e forbidden and at most d have c→b forbidden. If its cycle
contains t direct arcs and some other cycle contains any direct arc,
the absence of a two-cycle merge forces q−t≤2d. Two distinct
direct-arc cycles would then each contain at least q−2d arcs, contrary
to q>4d.

Suppose x is a path symbol on another cycle, with successor u in S.
For any direct arc a→b in the first cycle, swapping successors is
legal if x can use b and a can use u. Among q arcs at most
s−(r+d+1)=q−d−1 fail the first condition, and at most d fail the
second. Thus there is a legal switch, merging two cycles. This
contradicts minimality, and the cover is a single spanning cycle.
All S loops disappear in the final cover and all remaining edges
are real. Singleton exterior paths are permitted.

## At degree r+d with flexible orientation

If each endpoint has at least r+d actual S-neighbors, initialize
the same way and minimize the number of cycles over all path orientations
and cycle covers. The direct arcs still lie on a single cycle C.
Let U and T be their respective tails and heads, each of cardinality q.
In any remaining separate cycle, an exit e sees at most d members of T:
every such direct target otherwise permits a switch, unless the
associated direct tail misses the separator successor of e; at most
d tails can miss that vertex. Analogously an entrance sees at most d
members of U by swapping predecessors. Reverse the other cycle (and
its path orientations), which preserves a minimum-cycle cover and does
not alter U,T. Now both endpoints of every path outside C see at most
d members of each of U,T. The degree lower bound forces exactly d
neighbors in each and adjacency to all of S−U and S−T. Consequently
|U−T|=|T−U|≤d. Thus any failure at the tight degree has a joint
near-rigid separator bottleneck; this is not a complete characterization
when d>0. This is an elementary cycle-cover exchange method with
Hall’s theorem, not a claim of priority.

## Flexible paths lift at degree r+d when d≥1

In fact the near-rigid configuration can be removed: if d≥1 and
q≥4d+2, the degree threshold r+d on *both* ends suffices with flexible
orientations. Keep the minimum cycle cover and its direct-arc cycle C,
and suppose x is a path symbol on another cycle. Let u be its separator
successor and e its actual exit. Choose b∈N_S(e)∩T; this set has size
d by the tight-degree accounting. We will reroute just the direct
segments of C so that b has a direct predecessor a adjacent to u.
Swapping x→u and a→b then merges the two cycles.

If U=T, C is entirely the cycle on U. Choose a∈U−{b} adjacent to
both b and u, possible since |U|=q and at most 2d other vertices are
excluded by missing edges. Rebuild C by a spanning b–a path on U
followed by a→b, preserving the desired edge. The spanning path
exists by Ore’s Hamilton-connected degree-sum theorem: any induced
separator subgraph of order w≥2d+3 has minimum degree at least
w−1−d, hence every distinct nonadjacent pair has degree sum ≥w+1.

Otherwise let ℓ=|U−T|=|T−U|, with 1≤ℓ≤d, and I=U∩T.
The direct arcs on C split into ℓ directed path segments from
distinct prescribed starts in U−T to distinct prescribed ends in
T−U, with internal vertices exactly I. Their start–end pairing
must be retained; no other part of C is changed.

If b is one of the end vertices, keep its segment until last.
Choose a∈I adjacent to u and b (|I|≥3d+2).
If b∈I, choose one segment to be last, with start l and end v, and
choose a∈I−{b} adjacent to u,b,l. There are at most 3d+1 exclusions
and |I|≥3d+2. For the other ℓ−1 segments use their direct endpoint
edge when present, or a two-edge path through a fresh vertex of I
adjacent to both endpoints. Excluding a,b and at most ℓ−2 already
chosen internal vertices still leaves a common neighbor, because
|I|≥3d+2 and each endpoint misses at most d vertices of I.

There are q+ℓ vertices in the direct-segment system. In the first
case, after allocating the other segments and setting b aside,
at least q+ℓ−3(ℓ−1)−1=q−2ℓ+2≥2d+4 vertices remain. Use an
Ore spanning path from the designated start to a in that residue,
then append b. In the internal-b case begin the final path l→a→b,
and retain b while removing l and a from the residue. At least
q−2ℓ+1≥2d+3 vertices remain, so Ore supplies a spanning path from
b to v. Both replacements preserve every segment pair and use
each direct-segment vertex exactly once. Now a→b is direct and
a is adjacent to u; e is adjacent to b. The successor swap gives
a cycle cover with one fewer cycle, a contradiction.

At d=0 the degree-r theorem instead has the single exact rigid
obstruction described in the clique note. The present argument does
not establish an optimal slack q for d>0 or an unrestricted
toughness threshold. Ore’s source is
Hamilton connected graphs (1963), J. Math. Pures Appl. 42, pp. 21–27; see the statement and attribution in [On hamiltonian-connected graphs](https://onlinelibrary.wiley.com/doi/epdf/10.1002/jgt.3190180808).
