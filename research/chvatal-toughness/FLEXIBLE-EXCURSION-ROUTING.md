# Chvátal’s toughness conjecture: linear routing with flexible excursion order

**Status:** a linear-budget sparse-core lifting lemma and a structural
reduction for a smallest counterexample. Not a resolution, independent
review, or priority claim. The pairing remains prescribed on the
*exterior*; only the connections through the core are allowed to reorder
the excursions. Thus the earlier [arbitrary-pair barrier](PAIR-BUDGET-BARRIER.md)
does not apply.

## Flexible excursion lemma

Let a core A have order a and a boundary B. Take c≥2 above the
Hamilton-connected expander threshold, d=c+2, and integer m≥1 with
a≥100(d+1)m. Require the same local conditions as
[simultaneous sparse cores](SIMULTANEOUS-SPARSE-CORES.md):
every nonempty X⊆A∪B of size ≤m has at least d|X| neighbors in A−X,
and any two disjoint m-sets in A∪B have an edge if at least one
lies wholly in A. On an active subset of B put r prescribed objects:
disjoint boundary pairs representing exterior paths, and singleton
vertices representing exterior components of order one. All active
vertices are distinct. Assume at least two active vertices and
1≤r≤a/16.

There is one cyclic assembly through all exterior objects and all
vertices of A, using actual edges inside the core and from the active
boundary. It uses no inactive boundary vertex in its core connections.
The exterior objects are used in their entirety, but their cyclic
order and orientations are not prescribed.

Complete B to a clique only in the auxiliary host H on A∪B, so H is
m-joined. Initialize the working subgraph F on all of B. Its edges
are the fake edges representing those exterior pairs; the active
singletons are active path components, and all other boundary
vertices are inactive isolated placeholders. Then F is
(d,m)-extendable. For |X|≤m use expansion into A; for m<|X|≤2m,
joinedness leaves at least a−|X|−m+1≥d|X| neighbors in A−X.
Treat only the r active components for routing.

While there are s≥2 active paths, choose one endpoint in each of
floor(s/2) components for E1, and one endpoint in each other
component for E2. The sets are disjoint and no path is represented
in both. Let K=ceil(log(2m)/log(d−1)) and
```math
j(s)=\max\{1,\lceil\log_{d-1}(2m/\lfloor s/2\rfloor)\rceil\}.
```
Then 1≤j(s)≤K and each endpoint set has size at least
2m/(d−1)^j(s). Apply **Montgomery's Lemma 3.10**, not the
prescribed-pair corollary: it picks one endpoint from each set,
and supplies a joining path of length 2j(s)+1 with all internal
vertices outside F. It preserves extendability after omitting one
edge of the joining path. Reinsert that edge by Montgomery's
Lemma 3.9: its two endpoints are in the updated working graph
and each has degree at most two, hence at most d−1. Every working
endpoint degree is at most two (d≥4). This merges two active
components, keeping every original exterior fake edge. The joining
path has length at least three and all interior vertices lie in A,
so it cannot use an artificial B–B edge.

The total number of acquired interior vertices before reaching one
path is at most
```math
2r+\frac{12m}{\log(d-1)} .
```
Indeed floor(s/2)≥s/3 for s≥2 and
j(s)≤1+max(0,log(6m/s)/log(d−1)).
The decreasing positive logarithms sum to at most
the integral of log(6m/x) over (0,6m], which is 6m.
Since r≤a/16 and a≥100(d+1)m, the displayed budget is <a/4.
Throughout, therefore, |F|≤|B|+a/4≤|H|−10dm, which is the
actual size condition in Lemma 3.10.

Keep the two ends x,y of the final active path and all unused A
vertices as the final induced residue, deleting every other B
vertex. The ends are distinct: if r=1 the initial assumption
excludes the singleton-only case, and otherwise at least one merge
has occurred. Each has F-degree one. Extendability gives at least
(d−1)|X| open neighbors outside F for sets X in the residue of
size at most 2m, and subtracting |X| gives external expansion c.
Above 2m but below w/(2c), with w the residual order, joinedness
gives at least w−|X|−m+1≥c|X| (since w≥3a/4 and m≤w/4).
Also w/(2c)≥m, so the residue is a c-expander.
Its spanning x–y path cannot use a fake edge xy, because it has
at least three vertices and both prescribed endpoints.
Close the active path with it, then unpack the exterior paths.
All inactive B vertices belong only to exterior components and are
not taken as core vertices. The final cycle has no fake A edges.

## Consequence: no small relative joining scale in a minimal counterexample

Let G be a non-Hamiltonian t-tough graph (t≥1), on n vertices, that is
m-joined, with n≥200(d+1)m. Maximize d|X|−|N_G(X)| over sets of order
at most 2m, including empty. By the same deficit calculation as the
[original compression](CLIQUE-BOUNDARY-COMPRESSION.md), if the
maximum is zero, G itself is a c-expander, a contradiction. Otherwise
|X|<m, B=N_G(X) has size <d|X|, and the interior
A=V(G)−(X∪B) has the local expansion into A: for any small Y outside
X, |N_{G−X}(Y)−B|≥d|Y|+|B∩Y|. Relative joinedness is inherited,
each b∈B touches A, and a≥100(d+1)m.
Contract A into one new vertex z and complete B∪{z}; the resulting
J on X∪B∪{z} is t-tough and has fewer than (d+1)m vertices, by
the earlier torso cut comparison.

If J were Hamiltonian, keep the cycle portions meeting X but delete
the clique-side edges and discard z. The remaining exterior pieces
are paths with distinct endpoints in B, including isolated B vertices
as singleton pieces. Every piece meets B; in particular there are at
most |B|<dm<a/16. There are at least two active boundary vertices
because the two cycle neighbors of z are distinct elements of B.
The flexible excursion lemma lifts to a cycle in G, contradiction.
Thus J is non-Hamiltonian. In particular, if a smallest t-tough
non-Hamiltonian graph exists, it must have disjoint anticomplete sets
each of size floor(n/(200(d+1))) whenever that integer is positive.
This is a linear scale, strengthening the previous n/log n reduction.
It does not show such counterexamples cannot exist.

## Consequence: multiple local pockets and shared boundary vertices

Use the completed simultaneous torso and assign artificial links to
pockets as in the earlier theorem; first represent each b−z_i−b′
as a marked link, suppressing z_i. Process pockets one at a time.
The current cyclic ordering includes all skeleton and already routed
vertices and the yet-unprocessed marked links. Remove all links
assigned to the current pocket. The remaining pieces include bona
fide exterior paths (possibly with links belonging to other pockets)
and isolated boundary vertices where two removed links met. They
supply the distinct active objects of the flexible lemma. There is
at least one link because of the mandatory z_i visit; a single
removed link leaves an exterior path with distinct ends, and
otherwise the active boundary still has at least two vertices.
Reorder and reverse exterior pieces as needed but retain all
their actual edges and still-pending links. Thus lifted pockets
do not fix the orientation or pairing for later pockets.
The previous boundary-independence and pooled capacity arguments
still apply to the first torso cycle, because later reorderings
never destroy a yet-pending mark. Replace the logarithmic local
budget by k_i≤|A_i|/16. The resulting criterion covers shared and
repeated boundary ports as before.

## Application to matched or selected-disjoint expander bags

The tree-packing and parity method in [matched expander blocks](MATCHED-EXPANDER-BLOCKS.md)
gives an abstract Euler tour with physically distinct selected ports
in each bag. Suppose bag H_i of order n_i has all the protected-port
hypotheses there, n_i≥200(d+1)m_i, and the chosen tour asks for
r_i≤n_i/20 pairs in that bag. These linear bounds now suffice for
Hamiltonicity; the original order of the Euler tour need not survive.

To see this, expand the Euler ordering to an abstract cycle on all
selected port vertices, with each virtual within-bag transition
represented as one labelled link between the actual physical ports.
Process each bag once: delete its labelled links, keeping the actual
interbag edges and all other labelled links. Apply the flexible lemma
with B equal to the 2r_i selected ports and A the entire rest of the
bag (including unused ports). This has a≥9n_i/10≥100(d+1)m_i and
r_i≤a/16. Joinedness is inherited directly and expansion into A
follows from expansion that already avoids *all* ports. The reordered
cycle through the exterior paths preserves the future bags' labelled
links. At the end all bag links are actual paths and the cycle spans G.
Only the selected quotient edges must form a physical matching; the
proof does not require all unselected cross edges to be disjoint.
This is a sufficient replacement for the prescribed-pair algorithm,
not a proof that toughness always supplies an eligible bag partition.

Sources: [Montgomery, Spanning trees in random graphs](https://arxiv.org/abs/1810.03299),
Lemmas 3.9 and 3.10 (the latter credits Glebov–Johannsen–Krivelevich);
[Draganić et al., Hamiltonicity of expanders](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/hamiltonicity-of-expanders-optimal-bounds-and-applications/EEC052A6F6EA9C20F583B6C249B1C7CE),
Theorem 7.1. The use of the short **set-to-set** path lemma, rather
than arbitrary fixed endpoint pairing, is essential to the change in scale.
