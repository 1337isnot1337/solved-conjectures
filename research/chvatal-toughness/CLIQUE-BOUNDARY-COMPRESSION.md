# Chvátal’s toughness conjecture: clique-boundary compression

**Status:** exact counterexample-reduction criterion under an explicit joinedness
and routing budget. Not a resolution, independently reviewed result, or
priority claim. It strengthens the [pruned core checkpoint](PRUNED-EXPANDER-CORE.md):
the number of protected boundary vertices no longer enters the expansion
coefficient, and the filled smaller graph inherits toughness.

Let G be a finite simple t-tough graph (t≥1), of order n, that is m-joined:
every two disjoint m-sets have an edge. Let c≥2 be an integer above the
Hamilton-connected expander threshold of Draganić et al.; set d=c+2,
and put L=2 ceil(log(2m)/log(d−1))+1. Assume n≥100(d+1)m.
For a set U use N(U) for its external neighborhood.

Choose X maximizing d|X|−|N_G(X)| over sets of size ≤2m; take X empty
if the maximum is zero. If G is non-Hamiltonian, then X is nonempty.
Set B=N_G(X), and form J on X∪B∪{z} where z is new, B∪{z} is made a
clique, and all old edges incident with X are left unchanged. Write p=α(G[X]). The reduction is:
if 2p+(p−1)L≤n/4, then J is a non-Hamiltonian t-tough graph on
fewer than (d+1)m vertices. The budget is automatic, for example, if
m(L+2)≤n/4. Consequently an order-minimal non-Hamiltonian t-tough graph
cannot be joined at that scale. Joinedness with such a scale is not
known to hold for general tough graphs, or necessarily to persist at
the same relative scale after this compression.

The budget also follows from the sharper toughness-dependent condition
(L+2)(d+1)m ≤ (t+1)n/4. Indeed, with an independent I⊆X of maximum
size, deleting B∪(X−I) leaves the p isolated vertices of I and the
nonempty deep interior. Hence (t+1)p ≤ |B|+|X|−t < (d+1)m.
The [pair-budget obstruction](PAIR-BUDGET-BARRIER.md) shows that one cannot
replace the logarithmic budget with a uniform linear bound for arbitrary
prescribed pairings, even when all small sets expand outside the ports.

## Proof

For m≤|U|≤2m, joinedness implies |N_G(U)|≥n−|U|−m+1> d|U|.
Thus |X|<m. Let H=G−X. For every Y⊆V(H) of size at most m, maximality
applied to X∪Y gives the strengthened estimate
|N_H(Y)−B| ≥ d|Y|+|B∩Y|.
Indeed the external neighborhood of X∪Y is the disjoint union of
B−Y and N_H(Y)−B. Thus expansion is witnessed entirely outside the
whole boundary, including for sets Y containing boundary vertices.
If X is empty, H=G is a c-expander by joinedness and the small-set
estimate (for intermediate sizes use |N_G(Y)|≥n−|Y|−m+1). That case
is Hamiltonian.

When X is nonempty, its deficit is positive, |B|<d|X|, and the
deep interior A=V(G)−(X∪B) is nonempty. It is connected: the strengthened
expansion estimate excludes any component of order at most m, and two
larger components would violate joinedness. Each b∈B has a neighbor in A
by the same estimate on Y={b}. In particular J can be obtained by
contracting A to z and then filling the clique.

For a separator S of J, write S₀=S−{z} (a subset of X∪B). Every component
of J−S wholly in X stays a separate component in G−S₀, because all original
neighbors beyond X are in B. If there is a component of J−S meeting B, one
additional component is represented by any of its retained B-vertices.
If instead it meets z but no B, then B⊆S and the nonempty deep interior
represents one additional component of G−S₀. Since B∪{z} is a clique, at
most one component requires this extra count. Thus ω(G−S₀)≥ω(J−S),
and |S|≥|S₀|≥t·ω(J−S) when ω(J−S)≥2. Also |J|=|X|+|B|+1≤(d+1)|X|<
(d+1)m. Deleting B from G separates X from A, so |B|≥2t.

Suppose J has a Hamilton cycle. Take one minimizing the number of X-runs
and orient it. Two adjacent first vertices of distinct X-runs with
preceding B-vertices a,b would let us replace the two incoming crossing
edges by the edge between the first vertices and ab. Removing the incoming
edges leaves two paths, and adding the two new edges reconnects them into
one cycle with two fewer crossings. Thus there are at most p X-runs and
the same number of runs on the clique side. Keep the actual crossing edges.
Remove z from the ordering of its clique-side run: that run still has two
distinct B-ports, since z has no neighbor in X and both its cycle neighbors
were in B. Thus at least one run specifies a genuine pair. The singleton
runs now reserve a set Z⊆B, and the r nonsingleton runs specify mutually
disjoint pairs in B−Z, where 1≤r≤p.

Initialize the edgeless working
subgraph F on their 2r terminals in H−Z, and route the first r−1 pairs
using Montgomery’s Corollary 3.12, preserving (d,m)-extendability.
For |Y|≤m the number of external neighbors off V(F) is initially at
least d|Y|, since all initial removals and reserved vertices are in B.
For m<|Y|≤2m it is at least |H|−3m+1−|Z|−2r ≥ d|Y|.
Indeed |Z|+2r≤2p≤n/4 and |H|≥n−m.
The host has order ≥n−m−p, and throughout the embedding
|F|≤2p+(p−1)L≤n/4≤|H−Z|−10dm. Each pair's ports still have degree zero.
The final residue, deleting F except for the last pair of isolated
terminals, has order at least n−m−p−n/4≥n/2.
The extendability inequality yields at least (d−2)|Y|=c|Y| external
neighbors there for |Y|≤2m (subtract at most |Y| to pass from the
open neighborhood to the external one). For larger small sets use
joinedness as in the preceding checkpoint. The final residue therefore
has the published Hamilton-connected expander property. A spanning path
between the final ports fills the last gap. The original cyclic ordering is
recovered with all H vertices, without z or any fictitious clique edge.

Primary sources: Montgomery, [Spanning trees in random graphs](https://arxiv.org/abs/1810.03299),
Corollary 3.12; Draganić et al., [Hamiltonicity of expanders: optimal bounds
and applications](https://arxiv.org/abs/2402.06603), Theorem 7.1 in its
published version. The core/linkage method uses both directly; novelty
relative to graph torso and cyclability literature is not claimed.
