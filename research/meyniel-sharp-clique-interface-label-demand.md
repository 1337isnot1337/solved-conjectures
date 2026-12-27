# Meyniel's conjecture: sharp label demand on clique interfaces

Research checkpoint, 2026-12-27. Self-audited; not independently reviewed. This concerns retractions used as pursuit reductions, not an ordinary cop-number bound or a conjecture resolution. No priority claim.

The [previous checkpoint](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8119633537) showed that shared corridor interiors can be forced to have labels outside a clique separator. Here, at a prescribed-color clique separator of size \(k\), all \(\binom{k}{2}\) short-corridor midpoints can be forced to take **distinct** external labels. This is the maximum possible number of distinct forced labels on the shared interiors of a monochromatic clique in the canonical cubic model, since the common subdivision has exactly that many interiors. The construction also prescribes independent, disjoint choice lists of arbitrary positive sizes for the labels.

## Construction and forcing

Fix \(k\ge2\) and a nonempty finite set \(W_{ij}\) for each unordered pair \(i,j\in[k]\), all disjoint. Write \(W=\bigcup_{i<j}W_{ij}\) and \(W_i=\bigcup_{j\ne i}W_{ij}\), with unordered indexing. The target has a clique \(S=\{s_1,\ldots,s_k\}\), an independent set \(A=\{a_1,\ldots,a_k\}\), the clique \(W\), and one further vertex \(t\). Edges in addition to the two cliques are precisely:

* All edges between \(S\) and \(W\).
* For each \(i\), the edges from \(a_i\) to \(s_i\) and to every vertex of \(W_i\).
* All edges from \(t\) to \(S\).

Color \(S\cup A\) red and \(W\cup\{t\}\) blue. Removing \(S\) separates the connected private part \(W\cup A\) from \(t\), and every member of \(S\) individually connects \(t\) to the private clique. Thus \(S\) is an inclusion-minimal separator.

In any bipartite cube realizing this colored target, two adjacent red representatives have base distance exactly two. Let \(x\) be any base midpoint between \(s_i\) and \(s_j\). Because \(d_B(a_i,s_i)=d_B(a_j,s_j)=2\), the midpoint is within three of \(a_i,a_j\). Its label is in \(N_F[a_i]\cap N_F[a_j]=W_{ij}\). Different short edges have disjoint lists, so choosing all lists singletons forces distinct labels in every realization, not just in the canonical host. It also forces the physical midpoint sets for different shared edges to be disjoint.

## Each combination of listed labels extends

Use the canonical bipartite subdivision with lengths two for same-color edges and three for opposite-color edges. Prescribe the following labels on the interiors, read in the indicated direction, and fix all originals.

| Corridor | Interior labels |
| --- | --- |
| \(s_i s_j\) | any independently selected member of \(W_{ij}\) |
| \(s_i a_i\) | any member of \(W_i\) |
| \(w w'\), \(w,w'\in W\) | any member of \(W\) |
| \(s_i w\), \(w\in W\) | \(s_i,w\) |
| \(a_i w\), \(w\in W_i\) | \(w,w\) |
| \(s_i t\) | \(s_i,s_i\) |

Here is the full distance-three audit. A path following one corridor satisfies the map constraint, since every label there is adjacent or equal to every other one there (the short midpoints are common neighbors of their endpoints). A path with one intervening original has, between interiors, distances \(1+1\) or \(1+2\) in either order. At \(s_i\), both first and second labels are in the clique \(S\cup W\). At \(a_i\) they are in \(W_i\). At \(w\) the first labels belong to \(W\), and second labels are in \(S\cup W\). At \(t\) they are in \(S\). Thus those pairs are compatible. The case when the original itself is an endpoint is already checked by the single-corridor constraint.

A path going through two originals, with an interior endpoint, must traverse one short corridor and then go one step to a first interior. Across \(s_i s_j\), each first label at either end is adjacent or equal to the opposite original, because it lies in \(S\cup W\). Across \(s_i a_i\), first labels at \(a_i\) lie in \(W_i\), and first labels at \(s_i\) belong to \(\{s_i\}\cup W_i\); both directions satisfy the required adjacency. Across \(w w'\), all first labels are in \(W\), so again the opposite original is compatible. Two full corridors take at least four steps. These checks exhaust all paths of length at most three. The proof applies to every independent choice from the lists.

The target itself is cop-win: each \(a_i\) is dominated by any \(w\in W_i\); delete them all and every \(s_i\) is universal. This illustrates large necessary interface label demand in a graph of ordinary cop number one. The independent choices are not claimed to be pairwise distinguishable states for a particular dynamic program.

## A complementary ownership restriction

In the canonical odd-power model for a separator shared by pieces with no private cross-edges, two short shared corridors incident to the same original have midpoint distance at most \(2r=p-1\). Thus, if both midpoint labels are private, those labels must belong to the **same** piece. For any connected subgraph of short shared edges whose midpoints all carry private labels, the piece owning those labels is constant, by connectivity of the line graph (a single edge is immediate). This imposes a restriction on which pieces supply the labels, but the sharp example above shows it does not bound the number of distinct labels supplied by one piece. It does not assert ownership for midpoints whose labels are shared.

## Audit and prior art

I also constructed the explicit hosts for \(2\le k\le9\), with all lists of size one or all of size two and two alternating midpoint selections in the latter case. Direct radius-three breadth-first checks found zero incompatible labels across 5,387,946 ordered close pairs, including equality. This tests the construction, not the general forcing argument.

See [Hajiabolhassan–Taherkhani](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r17/pdf) for the underlying subdivision-power framework, [Joret–Kamiński–Theis](https://arxiv.org/pdf/0804.4145) for cop number and subdivisions, and [Erde v2](https://arxiv.org/html/2611.36721v2) for weak Meyniel rather than the full square-root conjecture. Targeted searches about retractions of bipartite powers and clique midpoints did not establish priority. The sharp count is only about labels on canonical shared midpoint vertices at the fixed exponent and coloring, not a lower bound on cop number, graph order, or algorithmic complexity.
