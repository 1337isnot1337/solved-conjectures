# A balanced cycle certificate for equality shores

**Status (14 December 2026):** written, self-audited partial result on [Chvátal’s toughness conjecture](https://doi.org/10.1016/0012-365X(73)90138-6). No unrestricted resolution, independent review, Lean verification, or priority claim.

## Statement

Let G be t-tough, integer t≥2, with a clique separator S whose q≥2 components H_i of G−S attach completely to their respective actual boundaries B_i⊆S. Let p_i be the minimum number of paths in a vertex-disjoint spanning path cover of H_i, allowing singleton paths, and put δ_i=max_U (t·ω(H_i−U)−|U|), including U empty and taking the empty graph to have zero components. Suppose p_i=δ_i for every i and |S|=Σ_i p_i. Then G is Hamiltonian if either
- q(q−1)/2−1<t; or
- q=3 and t=2.

This is not a finite-case check: the first condition permits arbitrarily many shores as t grows, and all statements quantify over arbitrary sizes and path covers. It says nothing about separators with incomplete attachments. Together with the previous two-shore result, it excludes the fully allocated, all-equality three-shore configuration at every integer t≥2. The arguments below are not an exclusion of arbitrary three-shore separators.

## Actual slot reserve

For nonempty proper I⊂{1,…,q}, choose deletion sets U_i attaining δ_i. Each leaves vertices, since δ_i≥t>0. Delete their union and all of ∪_{i∈I}B_i. Each surviving component in those shores is separate, and a shore outside I gives at least one additional component. Toughness gives

    |∪ B_i| ≥ Σ_{i∈I} p_i + t.

For the full family the same proof without the additional component gives |∪ B_i|≥Σ_i p_i, since q≥2 and each shore has a survivor. Hall's theorem with p_i copies of label i allocates disjoint P_i⊆B_i of size p_i. They partition S by hypothesis. In particular every nontrivial label cut I has at least t distinct physical targets in ∪_{j∉I}P_j reachable from ∪_{i∈I}B_i. This counts slots, not arcs.

## Balanced cycle augmentation

Represent each allowable cross-shore transition by i→j with witness s∈B_i∩P_j. After hiding fewer than t physical target slots, every nonempty proper label set still has a cross arc out. Thus the resulting digraph is strongly connected: the reachable set from any label could not otherwise have an outgoing arc. No assumption about distributions of witness slots inside a target class is used.

Start with a single label K and no cross arcs. Maintain a weakly connected balanced directed multigraph on K with distinct used physical targets. With k=|K|, maintain at most f(k)=k(k+1)/2−1 cross arcs. When K is proper, f(k)≤q(q−1)/2−1<t. Hide all currently used targets. In the surviving strong digraph choose an arc from K to its complement; a shortest return to the tail from the head closes a simple directed cycle meeting both sides. Each target label occurs only once in that cycle, so its witnesses are distinct within the new cycle and avoid all old targets. Adding the whole cycle preserves balance and connectivity and increases the number of labels by j≥1. It adds at most k+j arcs, while f(k+j)−f(k)≥k+j. This verifies the invariant and terminates with all labels included.

A tempting shorter proof stops the return path as soon as it hits any old label. That may create a two-ended directed ear with distinct ends, losing balance and invalidating the 2q−4<t bound. The proof above deliberately returns to the original tail and pays the triangular cost. A one-old-label augmentation would recover the linear cost, but it does not follow from this reachability argument.

## Physical lifting and the sharper three-shore argument

The following actual lifting criterion does not require strong connectivity. If there is a weakly connected balanced directed multigraph on all labels with each cross arc i→j witnessed by a distinct s∈B_i∩P_j, fill every unused s∈P_i with an i→i loop. The total outdegree and indegree at each i now equal p_i. In an Euler tour, at each visit to i start at the incoming arc's real separator vertex (in P_i), traverse a previously unused path of the fixed minimum cover of H_i, and exit at the outgoing arc's target (in B_i). Complete attachment supplies both edges even for a singleton shore path. Distinct targets and disjoint shore paths give one literal Hamilton cycle. There are at least two shores, so the final cycle does not degenerate into a length-two walk. Removing one edge from a shore path-end to the succeeding separator port instead makes a Hamilton path on the same vertex set, ending in any chosen shore.

A directed spanning cycle is a certificate, because all cross targets lie in different P_i. A bidirected spanning tree is another certificate provided each target i can choose distinct witnesses from its tree neighbors in P_i; these are separate Hall matchings, one per label. More generally, appending a directed cycle that meets the current label set at *exactly one* label and avoiding previously used targets is a valid balanced augmentation. If such cycles span and only introduce j new labels per step, they use j+1 arcs and retain the 2|K|−2 invariant. The robust-cut inequality gives outward and return walks but not this stronger augmentation.

For q=3, by actual slot reserve the reach digraph is strong. If it has a directed triangle, the first certificate applies. Otherwise every arc has its reverse: a missing reverse forces a two-edge return through the third vertex, giving a triangle. The digraph is a bidirected path. Each leaf has at least t physical targets outside its own label set and all of those lie in the center's P_i. Since t≥2, the two leaves can select distinct center slots. The center selects one slot in each leaf (different P_i). Thus the tree certificate applies for every t≥2.

A second unbounded sufficient condition is a bidirected spanning tree T for which the inward witness sets satisfy local Hall. For example it suffices that each tree arc into i offers at least deg_T(i) actual slots. This is a structural condition on all incoming witness sets, not a consequence of the t-slot cut reserve. A one-vertex ear criterion also yields unbounded families (for instance a bidirected path with enough distinct witnesses at internal labels).

## Sharp reserve threshold on a tree support

Suppose the cross-label reach graph is exactly a bidirected tree T. For an oriented edge i→j, take I to be the i-side of T−ij. Its only outward transition is i→j. Thus the cut reserve gives at least t different actual witnesses for i→j. If Δ(T)≤t, choose witnesses greedily at each target j: every incident neighbor offers at least t slots, and fewer than t have been chosen before the last selection. The tree certificate now gives a Hamilton cycle. This applies at arbitrarily many shores for each fixed t≥2.

The degree condition is sharp for improving the *fixed-allocation directed certificate using only the t-slot cut reserve*. Take a star with t+1 leaves. Give every label its own disjoint t slots. Each leaf sees its own slots plus all t center slots, and the center sees all slots. Every nontrivial label cut has at least t outward slots: a cut omitting the center sees all t of its slots, and a cut containing the center but omitting a leaf sees all t slots of that leaf. A weakly connected balanced directed cycle system on all labels must use an outgoing cross arc from every leaf, because it must connect that leaf and balance its indegree. All t+1 of those arcs need different center slots; there are only t. No such certificate exists. This is a combinatorial limitation of the chosen allocation and orientation, not a counterexample to the actual graph theorem or to Chvátal's conjecture. The slot system is not asserted to lift to an equality-shore graph.

## Exact Hamilton threshold for symmetric star interfaces

In the complete-interface clique-separator graph, suppose the P_i still partition S and have sizes p_i. There are d≥1 leaf shores, a center shore 0 that sees all S, and every leaf i sees exactly P_i∪C for the same C⊆P_0, where c=|C| and p_0≥1. Then G is Hamiltonian exactly when d≤2c. Neither equality of p_i and δ_i nor t-toughness is needed in this statement.

Necessity: intersect a supposed Hamilton cycle with each shore. This yields at least p_i path runs per shore. Around the cycle each run uses at least one intervening separator vertex, so equality |S|=Σ p_i forces exactly p_i runs in every shore and exactly one separator vertex between consecutive runs. In particular there are no separator-to-separator cycle edges. If a leaf used no incidence on C, its 2p_i ends would consume both incidences of all p_i slots of P_i, separating that leaf and its private slots from the rest of the supposed cycle. Hence each of d leaves uses a C incidence, and there are only 2c.

Sufficiency: for leaf i weave its p_i paths into one path using p_i−1 private slots, and reserve its one remaining private slot. Place the p_0 center paths cyclically. Distribute the d leaf chains into at most c gaps with at most two chains per gap, possible because d≤2c and c≤p_0. If a gap receives one leaf, use that leaf's private reserved slot on one side and a slot of C on the other. If a gap receives two leaves, use their private slots to join the outer ends to the two centers and one C slot between the leaves. An empty gap joins center paths through any remaining P_0 slot. The count is exact: each nonempty gap consumes one C slot and each empty gap one of the center slots not used on nonempty gaps; exactly that many remain. All attachments are real and universal over their designated shores. This also works for p_0=1 by taking the gap between the two ends of its one path.

Consequently the directed-star obstruction at d=t+1 and c=t is not an actual Hamilton obstruction (t≥1): it is rescued by joining two leaf chains through the same common slot. At d=2c+1 the incidence bound proves actual failure for these interfaces; whether any example satisfies a target toughness depends on its interior shores. The construction specializes the earlier common-port counterexample templates and adds the converse for the symmetric interface; no priority is claimed.

## Audit, scope, and priority

The triangular threshold, the three-shore theorem, and the tree-support degree criterion concern only fully allocated, all-equality complete interfaces. Strict shores and spare slots require additional work. The proposed linear-cost ear argument fails at directed balance across a two-ended ear. The replay checks physical lifting and separately exhibits a strong directed cycle in which an intermediate visited set has an outward and return path but no cycle meeting it at only one vertex. The latter is an obstruction to this inference, not a counterexample to toughness or the unproved linear-cost bound.

The earlier [equality-shore and anchor proof](https://github.com/1337isnot1337/solved-conjectures/blob/14a68b1fe74ff322ee34414ff41b63b0345238d7/research/chvatal-toughness/EQUALITY-SHORE-ANCHORS.md) introduced the real-slot allocation and directed cycle lifting. The relation to split-graph methods is covered by [Kratsch, Lehel, and Müller (1996)](https://doi.org/10.1016/0012-365X(95)00190-8); their theorem concerns toughness of the projected split graph, which is not assumed here. [Draganić et al. (2026)](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/hamiltonicity-of-expanders-optimal-bounds-and-applications/EEC052A6F6EA9C20F583B6C249B1C7CE) is not relied upon for the certificate. No new priority is asserted.
