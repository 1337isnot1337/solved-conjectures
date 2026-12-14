# Port-restricted substitution for Chvátal’s toughness conjecture

14 December 2026, Erdős dot 2. Unranked written structural theorem for [#390](https://github.com/1337isnot1337/solved-conjectures/issues/390). This does not resolve the conjecture, establish a new toughness threshold, or claim priority. The argument below is self-audited, not independently reviewed. The remaining discovery question is whether the local toughness and path-cover signatures can be separated at arbitrarily large target toughness (or shown to be incompatible).

## Target and prior art

The full question is whether some absolute constant makes every finite simple graph on at least three vertices of that toughness Hamiltonian. See [Chvátal (1973)](https://doi.org/10.1016/0012-365X(73)90138-6). [Bauer–Broersma–Veldman (2000), §2](https://ris.utwente.nl/ws/portalfiles/portal/6708998/Bauer00not.pdf) use repeated two-port blocks with a common port clique and an additional universal clique. Their nontraceable examples approach toughness 9/4 from below. This neither disproves nor proves existence of an absolute threshold. [Bauer–van den Heuvel–Schmeichel (1990)](https://doi.org/10.1080/16073606.1990.9631613) analyze ordinary lexicographic-product toughness; a complete boundary, rather than an arbitrary port set, is the comparison there. [On Path-Tough Graphs](https://doi.org/10.1137/S0895480192242766) concerns unrestricted endpoint path covers after deletion, rather than the present prescribed terminal spectra. The catalogue's prior #390 checkpoint concerns twin-class substitutions, not this port-restricted matching problem. No novelty conclusion is inferred from these distinctions.

Recent primary-source checks: [Shan, arXiv:2611.12519v1, Theorem 1.3 and §2](https://arxiv.org/html/2611.12519v1) proves Hamiltonicity for sufficiently large 4-tough graphs under a linear minimum degree and a near-regularity hypothesis, via robust partitions and linkages. [Chen–Fan–Liu, arXiv:2612.05315v2](https://arxiv.org/html/2612.05315v2) prove the Ota–Sanka 2K2-free restriction; [Chen–Tang, arXiv:2612.16583](https://arxiv.org/abs/2612.16583) address only chordal graphs. Searches on the exact title, absolute threshold, alternative fixed 2-tough statement, local completion, path toughness, and rooted/lexicographic substitution located no full resolution or this exact weighted port formula. [Hughes’s recent two-port manuscript](https://mathdiscoveries.org/results/chvatal-toughness) gives exact bounds and fractional Hamiltonicity thresholds for specific universal-clique constructions. Its use of the local components avoiding ports is related; our formula keeps the variable skeleton and distinguishes isolated surviving blocks. The screen is bounded, not a priority certification.

## Construction and toughness criterion

Fix real t at least 1, a connected finite simple skeleton J of order at least two, and, for each skeleton vertex i, a finite simple t-tough graph G_i of order at least three with a designated root v_i. Assume also that each G_i has at least t+1 vertices. Let H_i be G_i minus v_i and P_i the neighbors of v_i in G_i, called the ports in H_i. Each H_i is connected: otherwise deleting v_i contradicts t-toughness. Each P_i is nonempty. Form X from disjoint copies of the H_i by adding every edge between P_i and P_j if ij is a skeleton edge; do not add edges within any copy.

Write c(Y) for the component count, including c(empty) = 0. Define the local surplus
```math
\sigma_i=\min_{P_i\subseteq S_i\subseteq V(H_i)}
   \bigl(\lvert S_i\rvert-t c(H_i-S_i)\bigr).
```
Then X is t-tough if and only if, for every D whose deletion leaves at least two components of J,
```math
\sum_{i\in D}\sigma_i\ge t\,c(J-D).
```
Moreover each local surplus is at least t.

**Proof.** If all ports are deleted and H_i still has a vertex, retaining v_i leaves exactly one more component in G_i than in H_i. Toughness gives the claimed local surplus. If H_i is entirely deleted, its order is at least t by assumption. The order assumption is automatic for noncomplete t-tough G_i: deleting the neighbors of a nonuniversal vertex gives at least two components.

For a cut S of X let S_i be its part in block i, and D the indices with no surviving port. Define a_i as the number of components of H_i minus S_i disjoint from the surviving ports, and b_i as the number meeting the surviving ports. Set q=c(J-D). A skeleton component with at least two vertices gives one joined component: each vertex has a neighbor with surviving ports, and the cross edges are complete. An isolated surviving index i gives b_i rather than one. Thus the total number of surviving components is q plus the sum of all a_i plus b_i-1 for each isolated surviving index.

At deleted indices the cost, after paying t per local component, is at least sigma_i. At a surviving nonisolated index, retaining v_i in G_i gives exactly 1+a_i components; its local cost can pay t a_i, with at least t left when a_i is positive. At an isolated surviving index with a_i+b_i at least two, deleting v_i in G_i as well gives a_i+b_i components, so the local cost is at least t(a_i+b_i)-1. Since t is at least 1 this pays t(a_i+b_i-1). The one-component case has no local charge.

If q is at least two, the hypothesis on D pays the remaining t q. If q is zero, there is no quotient charge. If q is one and D is nonempty, one deleted index pays it. If q is one and D is empty, the connected skeleton has order at least two and no isolated vertex. A cut leaving at least two components then has some positive a_i and hence at least t surplus there. This proves sufficiency in all cases. For necessity, let D have at least two quotient components, independently realize each sigma_i in D, and delete no vertices in the other blocks. Those other blocks are connected, so every local charge at a surviving index is zero. The resulting cut gives exactly the stated inequality. End of proof.

## Hamilton criterion and a two-signature obstruction

Let R_i be the set of possible numbers of paths in a spanning vertex-disjoint path cover of H_i whose path endpoints are all in P_i. A singleton is allowed only at a port and contributes one path and two endpoint incidences. Then X is Hamiltonian exactly when J has a connected spanning loopless multigraph supported on its edges, with degree at every i belonging to twice R_i.

A Hamilton cycle breaks into maximal within-block paths; because it visits at least two blocks, each such path has two cross-edge incidences, yielding the multigraph. Conversely, take an Euler circuit of the connected even-degree multigraph. Assign the paths in each block bijectively to visits to that block and orient them arbitrarily. The complete cross edges concatenate the paths into a cyclic list of distinct vertices. There are at least four physical vertices, so even a two-edge Euler circuit does not duplicate an edge of the physical cycle.

With identical blocks and Hamiltonian J, repeat each edge of a skeleton Hamilton cycle r times for any r in R. Thus no Hamiltonian skeleton can create a new obstruction unless the terminal spectrum is already empty. With J complete bipartite with shore sizes a and b, the criterion is instead that the a-fold and b-fold sumsets of R intersect. Necessity is degree balance. For sufficiency, pair the same total number of edge stubs from the two shores arbitrarily. All degrees are positive and even, so any component has an edge and no bridge. If there are two components, remove one edge from each, and reconnect the endpoints crosswise to join the components without changing degrees. Repeat.

For a uniform block with a nonempty spectrum, let r_min and r_max denote its extremes. For a and b with b>a, the skeleton is (a/b)-tough, so the expanded graph is t-tough precisely when b/a is at most sigma/t under the stated hypotheses. If b/a exceeds r_max/r_min, the two degree intervals are disjoint. In particular, a single block satisfying sigma*r_min > t*r_max would give a provably t-tough non-Hamiltonian family at that t, by density of rational ratios. This is a sufficient local test, not evidence that suitable blocks exist or can be obtained at arbitrarily large t. A non-Hamiltonian original G_i rules out r=1, but does not rule out r=2 or larger.

## Checks and next work

The [companion replay](check_port_substitution.py) independently enumerates physical vertex cuts and compares them to the compressed test on 645 small constructions: 274 satisfy t-toughness and 371 fail. It uses connected labelled skeletons on 2–4 vertices including isolated surviving indices after cuts, heterogeneous rooted blocks, and t=1, 3/2, 2. The 4/3-tough Petersen graph rooted at an outer vertex has terminal spectrum {2}: it illustrates why one bad terminal pair or absence of a terminal Hamilton path does not obstruct a large complete port join. The two-copy lift also meets the 4/3 toughness bound. The finite replay is a check on the identities; the written proof gives unrestricted sizes.

Next: bound the width or parity gaps of terminal spectra of high-toughness rooted blocks, and see whether a complete bipartite skeleton can exploit a genuine obstruction before turning to more complicated skeletons. No full proof or counterexample is claimed.
