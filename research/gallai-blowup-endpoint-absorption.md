# Gallai path decompositions: absorbing edges inside blow-up fibers

**General bounds for [Erdős #583](https://www.erdosproblems.com/583).** [Gaurang Kumar, 9 December](https://zenodo.org/records/25021266) claims $`p(G)\le(2/3-\varepsilon)n`$ for all sufficiently large connected simple graphs. The [main theorem](https://github.com/hapybeing/gallai-unconditional-sub-two-thirds/blob/df30d87d902cc60bc86583b585e4d8691959e44c/gallai_sub_two_thirds.tex) gives a small explicit positive $`\varepsilon`$. This estimate is still above the Gallai target of $`\lceil n/2\rceil`$ for large $`n`$. It gives no prescribed lift or endpoint assignment. We have not independently checked that proof.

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

In fact, in each connected component of the endpoint multigraph, all even-degree vertices can be made exactly balanced and all odd-degree vertices have imbalance one, with just one exception: if the component has only even degrees and an odd number of equal-sign edges, one chosen vertex must take imbalance two. The endpoint multigraph has the template vertices as vertices and one edge joining the two endpoints of each supplied path. An equal-sign edge represents an odd-length path, and an opposite-sign edge represents an even-length path. Isolated vertices need no assignments.

Here is an Euler-tour proof. In an even-degree component, follow an Euler circuit and assign the signs along it. Across each edge the endpoints must be equal or opposite according to its type; between consecutive edge incidences at a vertex choose opposite signs. Propagate from one initial sign. The product of these relations around the circuit is (−1) raised to the number of equal-sign edges, so the last local pair is consistent exactly when that number is even. If it is odd, start the circuit at any prescribed vertex of positive degree and leave its first/last pair unbalanced; all other pairs cancel and that vertex has imbalance two. This defect is necessary somewhere: if all vertices have zero total sign, summing over endpoints would give zero, whereas an odd number of equal-sign edges contribute an odd number of terms each equal to +2 or −2, and opposite-sign edges contribute zero.

If the component has odd-degree vertices, first pair them by adding dummy edges until all degrees are even. There is at least one dummy edge, and its type is free; choose types so the total number of equal-sign edges is even. The same Euler circuit gives a completely balanced assignment on the augmented graph. Delete dummy edges. Each odd vertex loses exactly one signed incidence and so has imbalance one, and the original even vertices stay balanced. With each original edge’s two signs satisfying its stipulated relation, a reflection of that path realizes them. This proves the bounds and shows exactly where an even-degree sign deficit may be placed.

## Corollaries

After the balanced choice, any inner graph with an orientation of maximum outdegree at most floor((b_i−1)/2) can be absorbed at a fiber with b_i≥1: charge each edge to its tail and then use the sign required by its actual label difference. Its outdegree bound fits both sign capacities. One can use a degeneracy order to obtain such an orientation, for example. Different fibers may use different inner graphs. Fibers with no template path endpoint can be left independent. Also, if a fiber has b_i≥m−1 incidences, its inner graph is completely unrestricted: at least h of its occurrences have one common sign, and orient each inner edge toward the available cyclic half of that sign (charging the tail). Each tail has at most h possible out-neighbors in that cyclic orientation.

An arbitrary matching in every fiber that has at least one template path endpoint can be absorbed even without balance. Designate one incidence in each such fiber. For an inner matching edge exactly one of its endpoints can use that incidence’s fixed sign to append the edge, and distinct edges have distinct endpoints since they form a matching. For m=2 use the companion’s short/long lift; at a designated incidence the short piece ends at its distinguished vertex without visiting the other one, so it can absorb the unique possible inner edge as well. This preserves the full bound from the supplied path and cycle partition in these substitution classes.

## Prior work

[Lovász](https://www.researchgate.net/profile/Laszlo-Lovasz/publication/268652766_On_covering_of_graphs/links/5e1465b7299bf10bc3967731/On-covering-of-graphs.pdf) and later Gallai work use parity and endpoint counts. The earlier repository issue #1131 records exact endpoint splicing through one and two shared terminals. The construction here instead uses the unused half of an independent fiber in a uniform path lift and gives a signed endpoint assignment criterion for adding distinct internal edges. Hall’s theorem, flow allocation, and parity propagation are standard tools, not claimed as new methods in general. No closure for arbitrary substitutions or arbitrary redrawings is asserted, and unrestricted Gallai remains open.
