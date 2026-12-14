# Two-pole protections with arbitrary channel lengths

**Scope.** In the balanced complete-interface slot model, suppose a minimum-component support is disconnected and has at most 2t+1 canonical bricks, with integer reserve t. Its old terminal host admits no spanning protection consisting of internally disjoint paths between two poles. This is a partial structural exclusion for Chvátal's toughness conjecture, not a resolution or a claim that every terminal host has this form. Written self-audit only; no independent review or priority claim. The proof extends the short-channel result to arbitrary lengths and allows a direct pole edge.

## Setup and usable operations

Use the protected switch digraph and degree and reverse reserves of the [cut-class width argument](SEPARATOR-SERIES-WIDTH.md). With one protected tree per old quotient, the total protected count is at most 2t−1. A terminal SCC lies wholly in one old component by the switching lemma and has degree sum at least 2t, so its host C has at least t+1 bricks and is unique by the width bound. Enlarge protection only in C, to all edges of a bridgeless spanning R: an exterior terminal would already have been terminal before enlargement, because no outgoing arc from an exterior brick was removed and a terminal cannot mix old components. Thus every exterior brick reaches a terminal inside C, and the exterior forest has u≤t−1 edges.

Let R be a spanning two-pole protection with poles a,b and m channels. R is simple, so there are d∈{0,1} direct channels; write p=m−d. Write J for the number of internal vertices. Since the exterior forest protects one spanning tree per old exterior quotient,
```text
J+u ≤ 2t−2,     |P|=J+m+u,     m=p+d.
```
Indeed the host has J+2 bricks and the exterior at least u+1. Each exterior brick reaches some terminal SCC in the host. For an exterior group reaching the same terminal K, use W=Pred(group) and mark a host edge when its physical slot has an eligible label in W. There are at least t−u+ceil(d_P(W)/2) marks. Here d_P is the sum of degree incidences, not cut size. Also d_R(K)≥2t by the forward reserve.

If m=2, then R is a spanning cycle and |P|≤2t. No mark can touch K, since a single release from R retains connectivity and returns via W. If K=C this leaves no host marks, contrary to t−u>0. Otherwise K's cut in R has at least two edges, so at least t+1 protected slots touch K (half the sum of protected degree and cut size). Reverse reserve needs at least t visible protected slots, disjoint from those touching K. This would force |P|≥2t+1. We may therefore assume m≥3.

A pair of distinct releases on different channels is safe: each broken channel's remaining portions attach to the poles, and at least one intact channel connects them. In particular no mark touches K (a single direct departure then returns via W and the exterior into K). Also, if a pole is in K or is adjacent in R to a K vertex, no mark can touch that pole. Arrive by one edge on another channel and depart along the mark; when the arrival uses the same channel, the arrival vertex is already an endpoint of the marked end edge and needs no arrival release. This also applies to the direct pole edge. Say K *covers* a pole if it belongs to K or has such a neighbor.

A second operation will be used repeatedly. For any endpoint set A, if a K-incident edge f sees Pred(A), it can be released to reach some vertex v in A. If v is the endpoint of a marked edge on a different channel, release that edge as well to return via W and the exterior into K. Both releases together retain old connectivity and produce a mixed SCC. Thus, in failure, any f for which every vertex in A has a marked edge on a different channel must be invisible to Pred(A). The same operation can start with any designated physical slot at an actual vertex of K. These walks suffice for the mixed-SCC switching lemma; they need not themselves be simple directed cycles.

## Every exterior-reached terminal covers both poles and contains a pole

Write k for the number of internal vertices in K, and s for the number of channels containing at least one such vertex. The induced O-subgraph on the internal vertices outside K is a disjoint union of intervals. If it has rho nonempty intervals, it has J−k−rho middle edges (edges with both ends internal).

**Neither pole covered.** The degree bound gives k≥t, so s≥1. In every nondirect channel both near-pole vertices are outside K. Each channel touched by K therefore supplies at least two O-internal intervals and each other nondirect channel at least one: rho≥p+s. Since there are at least t−u marks, at least
```text
t−u − (J−k−p−s) ≥ p+s+2
```
of them touch poles. Each pole consequently has at least s+2−d≥2 marked nondirect end slots: there are at most p nondirect ends at the other pole, and at most d direct slots in total. Take A={a,b}. Every edge touching K is invisible to Pred(A), since each prospective return pole has two marked channels and one differs from the first release's channel. At least k+s≥t+s edges touch K: the internal degree sum is 2k and there are at least two cut edges per touched channel. The reverse reserve at Pred(A) needs at least t+m visible slots, since the poles have combined protected degree 2m. There are at most u+J+m−k−s≤t+m−2−s available, a contradiction.

**Exactly one pole covered**, say a. None of its end slots, including the direct edge if present, can be marked. Each nondirect channel has a b-near vertex in O, so rho≥p. If a itself is not in K, k≥t. Even allowing every b-end gives at most p+J−k−rho≤J−k≤t−u−2 marks, impossible. If a is in K, k≥t−m/2. Were there at most one marked b-end, there would be at most
```text
1+J−k−p ≤ t−u−1+m/2−p < t−u
```
marks, also impossible. Hence at least two b-end slots are marked. Take A={b}. Every K-incident slot is invisible to Pred(b) by the different-channel return. Each of the m channels crosses K's cut at least once; with d_R(K)=m+2k, at least m+k edges touch K. At most u+J−k≤t+m/2−2 slots remain to meet the reverse demand at least t+ceil(m/2), a contradiction.

**Both poles covered.** All marks are middle edges. If K contained neither pole, k≥t and the total available middle slots would be at most J−k≤t−u−2, again impossible. Thus every exterior-reached K contains an actual pole. The argument does not require every terminal SCC to be exterior-reached.

## One or two exterior reach groups

Assign each exterior brick to one terminal it reaches; there are at most two groups, since distinct terminal SCCs are disjoint and each reachable one contains a pole.

**One group.** All exterior protected incidences belong to W, so there are q≥t marked middle edges. Let r be the number of channels with such a mark and A the endpoints of all marked middle edges. Because the internal channel graph is a forest with no cross-channel vertices, |A|≥q+r, and d_P(A)=2|A|. Choose an actual pole in K. At least m−r of its incident slots lie on channels without any marked edge, and are invisible to Pred(A) by the different-channel return. But reverse reserve there requires at least t+|A|≥2t+r visible slots, so at most m−2−r can be invisible. This is impossible.

**Two groups.** Let K_1,K_2 be the two terminals, with marks M_1,M_2 for the two predecessor sets. Each terminal contains exactly one pole, so their internal counts satisfy k_1+k_2≥2t−m. The groups partition the exterior and together carry protected degree 2u; their predecessor sets can overlap, which only increases the lower bound
```text
|M_1|+|M_2| ≥ 2t−u.
```
Their union is among the J−p middle slots. Their intersection meets neither K_1 nor K_2 and is a forest on at most J−k_1−k_2 remaining internal vertices, so has at most J−2t+m edges. Thus
```text
|M_1|+|M_2| ≤ (J−p)+(J−2t+m)
            = 2J−2t+d ≤ 2t−2u−4+d < 2t−u.
```
This excludes two groups and completes the proof.

## Provenance and checks

The use of series classes is consistent with [Pritchard and Thurimella's cut-pair formulation](https://arxiv.org/abs/cs/0702113); the relation to [non-disconnecting paths](https://arxiv.org/abs/2202.09718) is that here an eligible marked departure must be removed with the arrival edge. The proof above concerns the Hall-reserve switching model. In particular it does not assert a general Hamiltonicity result for arbitrary subdivisions or general tough graphs. [Draganić et al.](https://doi.org/10.1017/fmp.2026.10039) and the December 2026 [(2P₂+P₁)-free result](https://doi.org/10.1016/j.disc.2026.115364) distinguish their results from the open unrestricted conjecture.

Run `node check_theta_host.js`: the replay tested 203 channel profiles, 16,766 paired deletions by direct connectivity, 453,607 terminal masks passing the degree and width inequalities, and 502,204 arithmetic profiles (337,962 also eligible for the two-group bound). These tests are supplements to the symbolic argument, not independent review.
