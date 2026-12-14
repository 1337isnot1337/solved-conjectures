# Chvátal’s toughness conjecture: pruning and completing an expander core

**Status:** conditional sufficient criterion, not a proof of the conjecture.
The argument below is self-audited only; no independent review or priority
claim. There is no proof that a general tough graph has the required joinedness
or bounded independence on deficient sets.

Use external neighborhoods N and write Γ(U) for the union of open vertex
neighborhoods, which can meet U. A graph is m-joined if disjoint sets of size
m always have an edge between them.

## 1. A receiver with prescribed pairs and a few deleted vertices

Let c ≥ 2 be an integer for which every c-expander is Hamilton-connected
(Draganić–Montgomery–Munhá Correia–Pokrovskiy–Sudakov, Theorem 7.1), let d=c+2,
let k,m ≥ 1 be integers, and put B=d+3k. Set
L=2 ceil(log(2m)/log(d−1))+1.
Assume n ≥ 100(d+k+1)m and 2k+(k−1)L ≤ n/4.
Suppose H is m-joined, has at least n−m vertices, and
|N_H(U)| ≥ B|U| for 1 ≤ |U| ≤ m. Then after deleting any set Z of at most k
vertices, the residual graph admits a spanning system of disjoint paths for
any prescribed r disjoint pairs, where 1 ≤ r ≤ k.

Indeed, put G'=H−Z, N'=|V(G')| and let F initially be the edgeless subgraph
on the 2r terminals. For sets U of size at most m, its external neighborhood
outside F has size at least B|U|−k−2r ≥ d|U|. For m < |U| ≤ 2m, m-joinedness
gives at least N'−|U|−(m−1) external neighbors, so after excluding F at
least d|U| remain by the stated size bound. This initializes
(d,m)-extendability: for all nonempty U of size at most 2m,
|Γ(U)−V(F)| ≥ (d−1)|U| − Σ_{u∈U∩V(F)}(deg_F(u)−1).
All degrees in F are at most d.

Connect the first r−1 pairs with paths of edge length L, using Montgomery’s
Corollary 3.12 successively. The lemma keeps F extendable, only uses internal
vertices outside F, and applies at each step: endpoints have degree zero and
|F| ≤ 2k+(k−1)L ≤ n/4 ≤ N'−10dm. Let W be the unused vertices plus the final
two terminals. It satisfies |W| ≥ N'−n/4 ≥ n/2. For U⊆W, 1 ≤ |U| ≤ 2m,
U∩V(F) consists only of isolated terminals. Extendability therefore gives at
least (d−1)|U| neighbors outside F in Γ(U). At most |U| of these can be in U
itself, leaving at least c|U| external neighbors in W. For larger sets below
|W|/(2c), joinedness gives at least |W|−|U|−m+1 ≥ c|U|, as m≤|W|/4 and c≥2.
And any two disjoint sets at the large-set threshold in W have an edge:
|W|/(2c) ≥ m. Thus G'[W] is a c-expander. Its spanning path between the last
two terminals completes the linkage. The other paths do not rely on the
last two terminals as shortcuts.

## 2. Prune by maximum deficit

Suppose G has order n and is m-joined. Choose X maximizing B|X|−|N_G(X)|
among sets of size at most 2m, including the empty set. This maximum is
nonnegative. Every set of size m through 2m has strictly negative deficit:
joinedness gives |N_G(X)| ≥ n−3m+1 > 2Bm. Hence |X|<m. For any Y⊆V(G)−X
of size at most m, maximality on X∪Y and
N_G(X∪Y) ⊆ N_G(X)∪N_{G−X}(Y) give |N_{G−X}(Y)| ≥ B|Y|. Consequently
H=G−X meets the receiver assumptions in Section 1. If the maximum is zero
take X=∅.

If the maximum is positive and G is t-tough, the maximizing set also
satisfies (t+1)α(G[X]) < (B+1)|X|−t. In fact the external nonneighborhood
of X is nonempty since |N_G(X)|<B|X| and (B+1)m<n. For maximum independent
I⊆X delete N_G(X)∪(X−I), which leaves at least |I|+1 components.
The strict inequality follows from the positive deficit.

## 3. Absorb the exceptional set without assuming it is connected

More generally, suppose X is any nonempty exceptional set for which H=G−X
is a receiver as above, α(G[X]) ≤ k, and completing H to a clique produces
a graph of connectivity at least α(G[X])+1. These hypotheses imply G is
Hamiltonian. Let J be the completion. Its independence number is at most
α(G[X])+1, so Chvátal–Erdős supplies a Hamilton cycle in J. Choose one with
the fewest maximal runs in X. The first vertices of those runs in an
orientation are independent: if x,y were adjacent with H-predecessors u,v,
delete ux and vy and add xy and uv. The two surviving paths have endpoints
x,v and y,u, so this makes one cycle with two fewer crossing edges. The
distinct predecessors both lie in the completed clique. Thus the cycle has
at most k runs on each side.

Keep its X-runs and their actual crossing edges. An H-run of one vertex
already gives a real two-edge bridge between consecutive X-runs; put all
such vertices in Z. The remaining H-runs specify disjoint pairs of different
vertices of H−Z. There is at least one such pair because |H|>k. Apply
Section 1 to span H−Z with precisely these pairs. Replacing those H-runs
gives one spanning cycle in G, with its same cyclic order of runs and no
added clique edges. Singleton X-runs cause no conflict; the two incident
crossing edges simply remain.

In particular, if G is t-tough for t ≥ (k+1)/2 and every positive-deficit
set of size less than m has independence number at most k, this yields
Hamiltonicity subject to the joinedness and size hypotheses. Indeed, the
completion cannot decrease connectivity; a noncomplete t-tough graph has
connectivity at least 2t. The complete case is immediate, and X=∅ follows
from Section 1 with one pair adjacent in H (or its Hamiltonicity as a
c-expander). It suffices to assume the independence bound for one maximizing
deficit set rather than for all deficient sets. The toughness inequality
in Section 2 is proportional to |X|, not an absolute bound by k; substituting
it for that hypothesis without a new argument would be invalid.

## 4. Why an ordinary geodesic does not protect excluded terminals

For every integer C≥2 and real t>0, there exist C-expanders of toughness
at least t with four distinct terminals a,b,u,v, such that the **unique**
shortest a–b path avoiding u,v uses every neighbor of u. Deleting that path
before routing the second pair therefore fails even in this strong host.

To see this, set M=max(C,ceil(2t)) and choose fixed degree D sufficiently
large. For arbitrarily large N choose a D-regular H on N vertices of girth
greater than 2(M+1), with nontrivial absolute adjacency eigenvalues bounded
by λ=2√(D−1)+1. The positive-probability fixed-girth event of Wormald and
the high-probability spectral bound of Friedman/Bordenave intersect (sources
and exact interpretation are in [the high-girth checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/e53cceaa25363f4c68d39fa2b7c3d88078edc632/research/chvatal-toughness/HIGH-GIRTH-BARRIER.md)).
Choose D so λ/D<1/(16C) and D/λ−2≥2t. Brouwer's spectral toughness bound
gives toughness at least 2t in H.

Here are the expansion details. For X of order s in H, Cauchy–Schwarz
on A1_X and orthogonal decomposition off the all-ones vector give
|Γ_H(X)|≥s/(s/N+(λ/D)^2), so |N_H(X)|≥4Cs for s<N/(8C).
For two disjoint sets each of size at least N/(8C), the expander mixing
inequality gives a positive cross-edge count because λ/D<1/(8C).
In particular H is a 4C-expander.

Since D is fixed, balls of radius M have bounded order; take an initial
segment P of length M+1 from a shortest path between vertices farther
apart than M. The endpoints a,b of P have P as their unique shortest path:
a second shortest path would give a cycle of length at most 2(M+1).
Take v outside P. Add a new vertex u with exactly the M internal vertices
of P as neighbors. The graph G−{u,v} still has precisely that shortest path.

The new graph G is C-expanding. For U of size <(N+1)/(2C), write
X=U∩V(H). If X is empty use deg(u)=M≥C. For 1≤|X|<N/(8C) the old small
expansion gives at least 4C|X|≥C|U| neighbors in H. Otherwise joinedness
in H gives |N_H(X)|≥N−|X|−ceil(N/(8C))+1≥C|U| for sufficiently large N.
For the large-set condition, removing u from a set of size ≥(N+1)/(2C)
leaves at least N/(8C) old vertices for sufficiently large N. In each
case external neighbors counted within H remain outside U. Finally a cut
S in G leaving at least two components is of one of two types. If
H−S has at least two components, G−S has at most one more, so toughness
2t of H gives |S|≥t·ω(G−S). If H−S is connected and nonempty, then u
must survive isolated, |S|≥M and ω(G−S)=2. If H−S is empty then
G−S has at most one component. This proves the advertised robustness
and pinpoints why the extendability argument, rather than a raw
shortest path argument, is used in Section 1.

## Sources and scope

- Chvátal, [Tough graphs and Hamiltonian circuits](https://doi.org/10.1016/0012-365X(73)90138-6), original general conjecture.
- Chvátal–Erdős, [A note on Hamiltonian circuits](https://doi.org/10.1016/0012-365X(72)90079-9), completed-graph Hamiltonicity.
- Montgomery, [Spanning trees in random graphs](https://arxiv.org/abs/1810.03299), Corollary 3.12, prescribed-length extendable paths, developing the Glebov–Johannsen–Krivelevich connection lemma cited there. See also the restatement in Lemma 2.9 of [Spanning clique subdivisions in pseudorandom graphs](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/spanning-clique-subdivisions-in-pseudorandom-graphs/3581CE395DAD434B65BD031EB45BED18), a close precedent for filling one final path.
- Draganić et al., [Hamiltonicity of expanders: optimal bounds and applications](https://arxiv.org/abs/2402.06603), Theorem 7.1 of the [published version](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/hamiltonicity-of-expanders-optimal-bounds-and-applications/EEC052A6F6EA9C20F583B6C249B1C7CE). Sections 5 and 7 are substantive precedents for retaining expansion in a residue and Hamilton-connected completion.
- Fournier's cyclability and later [connected-subgraph extensions](https://www.sciencedirect.com/science/article/abs/pii/S0012365X22000140) address cycles through a specified set; that is not on its own spanning completion with prescribed paired visits. The content here is a synthesis with explicit hypotheses, not a novelty claim.
