# Gallai path decompositions: absorbing edges inside blow-up fibers

14 December 2026. Exact assignment test for extending prescribed lifted paths, and an unconditional sign-balancing lemma. Structural results only; unrestricted Gallai remains open. Direct written self-audit, no independent review, formal verification, or priority claim.

## Slots in an odd independent blow-up

Fix a simple-path decomposition of a template Q, or a path–cycle decomposition in which cycle edges are handled separately by [the cycle construction](gallai-uniform-independent-blowups.md). Replace each vertex by a fiber labeled by Z/mZ, where m=2h+1≥3, and start with the independent blow-up. A supplied template path lifts into m simple paths as in the companion proof. At each end fiber, it supplies one lifted path endpoint at every level x. For that template incidence the endpoint’s lifted path has already used x and all h levels in one of the two cyclic directions, and none of the h levels in the other. Call the unused direction its sign, either + (increasing) or − (decreasing). Appending an edge from x to an unused level within this fiber is always legal. The two endpoints of a template path lie in different fibers, so extending both does not create collisions.

Under one choice of reflection for the whole lift, the two endpoint signs are equal for an odd-length path and opposite for an even-length path. Indeed the unreflected interface starts on the left with used levels decreasing from its endpoint, and finishes on the right with the same used direction relative to its endpoint. The local reflections alternate from interface to interface, so the last interface is unreflected exactly when the template path length is odd. Reflecting the entire lift interchanges + and − at both endpoints. Paths from different template pieces remain edge-disjoint since the bipartite interface edges were disjoint.

## Exact assignment test for a fixed choice of signs

For each template vertex i let b_i⁺ and b_i⁻ count supplied endpoint incidences of the two signs after the reflections. Now add an arbitrary graph H_i inside fiber i. For an internal edge xy, exactly one of y−x and x−y lies in {1,…,h}. Thus xy can be appended either at a + endpoint of one vertex or at a − endpoint of the other. Construct a bipartite slot graph on the labeled vertices (x,+), (x,−): one edge represents each actual internal edge, joining its two allowed slots. Give every slot of sign ± capacity b_i^±.

All inner edges can be absorbed without adding paths, using at most one extension per original lifted endpoint, if and only if every subset S of slots satisfies
```
number of slot-graph edges with both ends in S ≤ total capacity of S.
```
Necessity assigns each such edge to an endpoint slot inside S. For sufficiency, form the bipartite allocation graph with each inner edge on the left and the allowed copies of its two slots on the right. If F is a set of left vertices and S is the union of their slot neighborhoods before copying, then F consists of edges inside S, so the displayed test is Hall’s condition. Zero-capacity slots can be included in S without contributing to the right side. The assignment can equivalently be found by a capacitated flow. Each used copy is an actual available endpoint occurrence, all extensions are simple, and a template cycle lift is not used in this test. Conversely the condition is asserted only for the stipulated one-edge extension mechanism with fixed reflections, not for arbitrary redrawing.

## Choose nearly balanced signs directly

Let b_i be the total number of template path endpoints at i. Reflections can be chosen simultaneously so that
```
|b_i⁺−b_i⁻| ≤ 1 if b_i is odd, and ≤ 2 if b_i is even.
```
In particular both signs have at least floor((b_i−1)/2) occurrences when b_i≥1.

To prove this, pair the endpoint incidences arbitrarily at each template vertex, leaving one unpaired just when its endpoint count is odd. Each pair asks for opposite actual signs. Make a constraint graph whose vertices are the template paths and whose edges are the paired incidences, with a parity label expressing which reflections satisfy that pair. Each vertex has degree at most two because a path has two endpoints; parallel constraints are allowed. A component that is a path, isolated vertex, or consistent cycle can be assigned with every constraint satisfied by following its parity labels. On an inconsistent cycle, remove one constraint, satisfy the remaining path of constraints, and leave one violated pair at the template vertex of the removed constraint. A full reflection of all paths in that component preserves every satisfied constraint and lets the violated pair contribute either +2 or −2 at that one template vertex. No unpaired incidence lies in such a component, as both endpoints of each path in a cycle have been paired.

First fix all path components. At a template vertex this gives at most one unpaired sign. Now group the inconsistent cycles by where their constraint was removed. Choose their flips independently to cancel in pairs. If one contribution of size two remains and there is an unpaired sign, choose its sign opposite that sign, giving imbalance one. With no unpaired sign the imbalance is at most two. This proves the claim and gives a direct construction.

## Corollaries

After the balanced choice, any inner graph with an orientation of maximum outdegree at most floor((b_i−1)/2) can be absorbed at a fiber with b_i≥1: charge each edge to its tail and then use the sign required by its actual label difference. Its outdegree bound fits both sign capacities. One can use a degeneracy order to obtain such an orientation, for example. Different fibers may use different inner graphs. Fibers with no template path endpoint can be left independent. Also, if a fiber has b_i≥m−1 incidences, its inner graph is completely unrestricted: at least h of its occurrences have one common sign, and orient each inner edge toward the available cyclic half of that sign (charging the tail). Each tail has at most h possible out-neighbors in that cyclic orientation.

An arbitrary matching in every fiber that has at least one template path endpoint can be absorbed even without balance. Designate one incidence in each such fiber. For an inner matching edge exactly one of its endpoints can use that incidence’s fixed sign to append the edge, and distinct edges have distinct endpoints since they form a matching. For m=2 use the companion’s short/long lift; at a designated incidence the short piece ends at its distinguished vertex without visiting the other one, so it can absorb the unique possible inner edge as well. This preserves the full bound from the supplied path and cycle partition in these substitution classes.

## Prior work

[Lovász](https://www.researchgate.net/profile/Laszlo-Lovasz/publication/268652766_On_covering_of_graphs/links/5e1465b7299bf10bc3967731/On-covering-of-graphs.pdf) and later Gallai work use parity and endpoint counts. The earlier repository issue #1131 records exact endpoint splicing through one and two shared terminals. The construction here instead uses the unused half of an independent fiber in a uniform path lift and gives a signed endpoint assignment criterion for adding distinct internal edges. Hall’s theorem, flow allocation, and parity propagation are standard tools, not claimed as new methods in general. No closure for arbitrary substitutions or arbitrary redrawings is asserted, and unrestricted Gallai remains open.
