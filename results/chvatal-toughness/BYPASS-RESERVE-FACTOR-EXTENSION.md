# Bypass reserves for deleting and prescribing arbitrarily many edges

15 December 2026. Structural partial result toward [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). There is no conjecture resolution, priority claim, formalization, or independent review. Unlike the prescribed-forest result, the sufficient toughness does not grow with the number of prescribed edges, but the bypass condition is a separate hypothesis.

**Toughness resilience.** Let G be a finite simple t-tough graph, t>0, let F be any set of edges, and put H=G−F. Suppose each uv in F has a finite family of u–v paths in H with nonnegative weights totaling at least q>0 per edge. Across all these families combined, the weight of paths using any vertex *internally* is at most one. Then H is at least
```text
min(q/2, tq/(t+q))-tough.
```
The path families may have shared endpoints and need not be disjoint. For length-two bypasses, assigning q distinct common neighbors to each edge, disjoint across all assignments, suffices when q is integer.

**Proof.** Let X be a vertex set leaving c≥2 components of H−X, and let j count edges of F between two distinct such components. Both endpoints of each counted edge survive, so every associated bypass path meets X at an internal vertex. Their total required weight is at least qj; charge each path's weight to one of its internal vertices in X. Its load cap gives |X|≥qj. Adding back the j edges decreases the number of components by at most j, hence c(G−X)≥c−j. If G−X is still disconnected, toughness gives |X|≥t(c−j). Since j≤|X|/q, rearranging yields |X|≥tq c/(t+q). If G−X is connected, its j edges must connect the c components and hence j≥c−1. Thus |X|≥q(c−1)≥qc/2. This also excludes H being disconnected before any vertex deletions. No assumption on the cardinality or degree of F was used.

**Extension to exact-degree factors.** Suppose we want a factor of G containing F and with a prescribed integer degree b(v) at every vertex. For each v put f(v)=b(v)−deg_F(v). If 1≤a≤f(v)≤B≤2a for integers a,B, f(V) is even, the graph has order at least B²/a+1, and the resilience lower bound above is at least B²/a, then the [published f-factor criterion](https://combinatorialpress.com/jcmcc-articles/volume-083/a-toughness-condition-for-the-existence-of-f-factors-in-graphs/) gives a factor of H with degree f. Its edges are disjoint from F; adjoining F gives the required degrees in G.

In particular, **at toughness eight**, any matching, of any size, with a bypass reserve q≥8 extends to an actual spanning 2-factor on graphs of order at least five. In this case f is one at the matching endpoints and two elsewhere, and the total is even. For small complete graphs, matchings extend directly. A factor containing such a matching crosses every cut it hits at least twice, because the intersection of a 2-factor with a cut has even size. The conclusion is not that the factor is connected. Nor is it that an appropriate reserve or matching exists for arbitrary weighted laminar tests.

**Why the separate hypothesis matters.** Two disjoint odd cliques joined by a full matching are arbitrarily tough when the clique orders grow. Their full crossing matching has no bypass paths at all after deleting it, and it cannot be included in a 2-factor: it would give an odd cut intersection. Thus high original toughness without a bypass hypothesis cannot give arbitrary matching extension. By contrast, a chain of wide clique layers with all consecutive joins supports a crossing matching meeting every prefix cut, with eight distinct common-neighbor reserves per edge by choosing the matching endpoints and reserves inside suitably large layers. That example is already Hamiltonian; it shows that the certificate can be independent of the size of a long nested cut family, not that every laminar family has a certificate.

**Attribution.** The toughness criterion for exact demands is the cited external result. The deletion proof is a separate component count using the internal-vertex load capacity. Related [work on prescribed (g,f)-factors](https://combinatorialpress.com/ars-articles/volume-167/toughness-and-gf-factors-in-graphs-with-prescribed-properties/) treats different constraints. Searches for matching deletion, bypass path charges, and toughness resilience did not certify priority. [Chen, Folz and Shan](https://arxiv.org/abs/2612.22466v3) report a proof of Chvátal’s toughness conjecture for general graphs. In the [prescribed-path setting](https://arxiv.org/html/2612.16583v1#S1) a universal construction of a suitable reserve, or another way to handle unbounded laminar support, is still missing.

## A single bypass per prescribed matching edge

When F is a matching M, the same bypass hypothesis gives a complementary bound valid even for small q:
```text
toughness(G−M) ≥ min(tq/(2(q+1)), (|V(G)|−2)/2).
```
Fix a cut X of H=G−M leaving c≥2 components and let j count the crossing matched edges as before, so j≤|X|/q. Choose a representative vertex from each component. For each crossing matched edge not joining two representatives, delete one of its nonrepresentative endpoints. This costs at most j additional vertices and leaves only a matching between representatives crossing the former components. Thus for c≥3 at least ceil(c/2) different components remain, at least two, and toughness of G yields
```text
(1+1/q)|X| ≥ |X|+j ≥ t ceil(c/2) ≥ tc/2.
```
For c=2 with a nonsingleton component, fix the other representative and choose the nonsingleton representative not joined to it by M; there is at most one forbidden choice. Both components then survive separately, giving the stronger bound |X|+j≥2t. For two singleton components, |X|=|V(G)|−2. This completes all cases.

In particular, in any 16-tough graph, an arbitrarily large matching extends to a spanning 2-factor if it has a single bypass path for each edge, with pairwise disjoint internal vertex sets and none of the matching edges used on the paths. This is q=1 and the residual bound is four when the order is at least ten. A smaller 16-tough graph is complete because a nonedge gives a cut of size n−2 leaving two vertices. The order-at-least-three complete case extends directly as before. Distinct common neighbors for all matched pairs are one way, but not the only way, to satisfy the single-bypass certificate. This uses the matching-specific representative deletion and does not follow from the general edge-set bound at q=1.

[Direct bounded replay](check_bypass_reserve_factor.js): removes edge sets with certified length-two bypasses and compares the claimed lower bounds to exhaustive vertex-cut toughness on each fixture. This sanity check is not the proof or independent mathematical review.

A girth constraint shows why even the single-bypass certificate is not automatic. In a graph of girth g, a bypass for a deleted edge has at least g−2 internal vertices, since adding the edge back closes a cycle. Unit vertex capacity therefore forces q(g−2)|F|≤|V(G)| by counting path load. This is a limit of the certificate, not an obstruction to 2-factors or Chvátal's conjecture. In particular, singleton cuts already have degree-two crossing in any spanning 2-factor and do not need a separate matching witness.
