# Tutte's 3-flow conjecture: two terminal pairings and residual phase cuts

**Scope:** a structural sufficient condition and exact algorithm within a prescribed two-pairing construction. Not a proof for all 4-edge-connected graphs. Direct written self-audit only; no independent review, formal verification, or priority claim.

## Two fixed path systems

Let O be the set of odd-degree vertices of a loopless multigraph G. Suppose there are two supplied edge-disjoint systems of paths, each routing a pairing of O, with no edge reused within either system. Trails may be shortened to paths if desired. In a 4-edge-connected graph two edge-disjoint spanning trees exist by the Nash–Williams–Tutte theorem. In each tree its O-join consists of exactly the edges whose deletion has a side with odd O-count; split that join into edge-disjoint paths with each terminal used once as an endpoint. Thus the two-system premise itself follows from 4-edge-connectivity, but the useful residual hypotheses below do not.

Let R be the graph after removing the paths of both systems. Take the two abstract pairings on O together, keeping a parallel pair if they agree on an endpoint pair. Their union consists of even cycles. Fix alternating base terminal signs on each such cycle. On cycle j, there are two permitted choices: retain these signs or reverse them by a phase epsilon_j in {+1,−1}. Both supplied systems can then orient every path from its positive terminal to its negative terminal. Their joint divergence is twice the chosen sign at each terminal and zero elsewhere, including at internal transit vertices.

For each vertex subset S and each pairing cycle j, let a_j(S) be the sum of the base signs of the terminals of that cycle in S. A phase choice can be completed with a third unit of the same divergence at each terminal in R if and only if
|sum_j epsilon_j a_j(S)| ≤ |delta_R(S)|
for every S. Necessity is cut capacity. For sufficiency, put unit capacities in both directions of every edge of R, connect a super-source to all positive terminals and negative terminals to a super-sink with unit capacity, and use integral max-flow. Opposite flows on one edge can be canceled. The cut condition supplies one unit at every signed terminal and zero divergence elsewhere. Unused edges are Eulerian: deleting two O-joins preserves the odd-degree set O in R, and the chosen residual arcs have odd incidence precisely there. Orient the unused edges along Euler circuits. The whole orientation then has divergence +3 or −3 at O and zero at other vertices, hence is a nowhere-zero modulo-three orientation.

This is an exact test for a completion with the two fixed path systems and aligned phases. A negative answer does not exclude a 3-flow using another choice or another construction.

## A polynomial exact phase test under a cut-support promise

Suppose every violated residual cut that can arise during the following separation procedure has at most two nonzero coefficients a_j(S). A sufficient input promise is that every residual cut has that property. Start with no equations on the phases; pick any phase choice satisfying those already recorded. Use max-flow to test it and obtain a violating cut if the test fails.

A cut with one nonzero coefficient either rules out all phase choices or none. With two nonzero coefficients a,b the two magnitudes possible are |a|+|b| and the absolute difference of |a| and |b|. If the smaller magnitude still exceeds the capacity, there is no aligned completion. Otherwise a violating cut gives one signed equality between the two phase bits, requiring the smaller magnitude. Record it and continue. A violated equality is either inconsistent with equations already known or merges two previously independent parity components; it cannot be implied by those equations because it fails at the phase choice just tested. Thus at most one fewer than the number of phase cycles of successful new equalities are needed, followed by a final success or failure certificate. If a larger-support violating cut is encountered, this algorithm identifies the obstacle without declaring the construction infeasible.

For a forest R it suffices to check its component vertex sets for zero total imbalance and one shore of each edge deletion for absolute imbalance at most one. This follows from the unique possible signed net flow on a tree edge. Thus when all these component and edge-cut coefficient vectors have support at most two, exact aligned feasibility follows by parity propagation without needing the promise on all other cuts.

## Common pairs can be eliminated exactly

No residual load or connectivity assumption is needed for pairs on which the first two systems agree. Let C be the set of those common pairs. Add one *virtual* edge to R for each pair of C, forming R-plus, even if its endpoints were in different residual components. Keep phase variables only for the even cycles of the two pairings of length at least four. Their demands are plus or minus one at their terminals; require zero divergence at the common-pair terminals in R-plus.

This transformed exact test uses the same residual cut inequalities as before, but on R-plus and with no coefficients from the common pairs. Indeed, an aligned orientation of R extends by orienting each virtual edge in the opposite direction to its common pair paths, giving zero divergence at its endpoints. Conversely, choose the orientation of each common pair in the two original systems opposite its virtual edge. Removing the virtual edges from the R-plus orientation supplies exactly the necessary third divergence for these terminals; the long-cycle terminals are unchanged. That a demanded orientation of R-plus can be tested by integral flow and Euler completion follows as before: its odd vertex set is exactly the set of long-cycle terminals, because the added virtual edges toggle both endpoints of each common pair.

In particular, if the two supplied path systems route the **same terminal pairing**, R-plus is Eulerian. Orient Euler circuits, remove the virtual edges, and point the two original paths of every pair opposite their virtual edge. This constructs a 3-flow with no premise whatsoever on R's components or path congestion. The following tree-path result is an independent routing refinement, but is not needed in this common-pair case.

## An independent load-two tree routing lemma

There is a useful unconditional case of the phase conditions. Suppose the first two path systems realize the same pairing, and R is a forest containing the unique path for every matched pair. Suppose each residual edge belongs to at most two of those paths. The paths in R need not be disjoint. Then G has a 3-flow.

Here is the path-orientation lemma used in the proof. Any family of simple paths in a forest with edge load at most two can be directed so that whenever two paths share an edge they traverse it in opposite directions. In fact each path has one phase bit, and every intersecting pair gives one equality or inequality between their phases; the relative constraint is constant along their common portion, which is a path in a tree. It suffices to see that every simple cycle of these constraints is consistent.

Take such a cycle of paths P_1 through P_k. For each consecutive pair choose a representative common edge e_i; these edges are distinct since the load is at most two. Subdivide them at their midpoints. Orient each P_i from the midpoint of e_(i−1) toward the midpoint of e_i. The chosen portions concatenate to a closed walk in the original forest with these subdivisions. At the midpoint of e_i, the entering and departing portions must use the same half of that edge: otherwise that closed walk uses at least one forest edge exactly once, because no other path in the family traverses e_i, impossible. Therefore the two paths run oppositely on e_i, realizing the required constraint. This realizes every constraint cycle, so consistent phases exist globally.

Apply this lemma to the residual paths. Use their resulting endpoint signs to orient both earlier routes of the same pairs. Cancel the opposite arcs on doubled residual usages. Residual divergence stays unchanged and every retained edge is used at most once. Orient the Eulerian leftovers as before. This needs no choice of a third edge-disjoint path system.

## Prior art and audit

The standard dimension-free target is the 4-edge-connected assertion in [Lovász–Thomassen–Wu–Zhang](https://www.sciencedirect.com/science/article/pii/S0095895613000506). [Li–Li, arXiv:2609.08377](https://arxiv.org/abs/2609.08377) treats specified forbidden edge-cut ranges, and [Jafari, arXiv:2610.07034v4](https://arxiv.org/abs/2610.07034v4) handles prescribed residues under stronger tree-packing conditions. The residual cut test is ordinary integral max-flow; tree paths and their edge-intersection graphs are classical, e.g. [Golumbic–Jamison](https://www.sciencedirect.com/science/article/pii/0095895685900887). A bounded search did not identify the particular signed-phase separation and load-two transfer stated here; no priority claim is made.

The direct audit checked parity at terminals that also carry transit, cancellation on opposite arcs, the max-flow cut signs, termination of the parity separation algorithm, and the midpoint argument for intersecting tree paths. No premise guaranteeing the requisite residual structure in a general 4-edge-connected graph is claimed.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/41cf9dc888e5fd63a21c92d7ce97967361cdfa5b/research/tutte-three-flow-two-pairing-phases.md), blob `3eacc031af4607db21e7eae8dbf879cabfb25156`.
