# Subdivided-core obstructions in a protected terminal host

Scope: the balanced complete-interface separator model with integer reserve t and a disconnected minimum-component support with at most 2t+1 canonical bricks. This gives exclusions and tests for the terminal host, not a resolution of Chvátal's toughness conjecture. Written self-audit, no independent review or priority claim. Notation follows the [bridgeless host](SEPARATOR-BRIDGELESS-HOST.md) and [block certificate](SEPARATOR-BLOCK-TERMINAL-CERTIFICATE.md).

## A weighted bad-entry test

Fix a bridgeless spanning protection R in the unique terminal host C, and protect one tree in each other old quotient. Write P for all protected slots, and u for the number of protected slots outside C (so u≤t−1 as before). For a host slot e let B_e be its set of bad entry bricks: an entry is bad if no simple entry-to-endpoint path in R can be removed along with e without disconnecting R. This set is defined using the protected physical graph, not slot eligibility beyond the actual chosen support endpoints.

Choose an exterior brick z, a terminal SCC K reached from it, and W the predecessors of z in the protected digraph. More generally group any exterior bricks that all reach the same K and use the predecessor set of that group. Then every protected C-slot visible to W has K contained in B_e. Otherwise from a usable entry in K release its safe route and the departure and reach W, the exterior group, then K again, giving a mixed SCC while retaining a connected protection of each old quotient. By reverse reserve at least t+ceil(d_P(W)/2) protected slots see W, and at most u are outside C. With d_R(K)≥2t this proves a necessary condition on some host entry set:
```text
#{ e in R : K is contained in B_e } ≥ t + ceil(d_P(W)/2) − u.
```
In particular, if d_R(B_e)<2t for every e, no such R is possible. This uses the protected degree of the entire bad-entry set, not the worst number of bad exits from a single entry. The latter is complementary to this test.

## Fully subdivided cores

Suppose R is the one-subdivision of a loopless 3-edge-connected multigraph F. Distinct original physical edges get distinct midpoints. Any deletion set using at most one half-edge per original edge leaves every midpoint attached. If it breaks at most two original chains, the unchanged chains still connect all branch vertices, by the 3-edge-connectivity of F.

For a terminal K let B(K) be the set of original branch vertices that are either in K or adjacent in R to a midpoint in K. If a half-edge e at branch a is visible to W and a lies in B(K), choose its useful entry as follows. From the branch a itself use the empty path; from the midpoint of e use the empty path at that endpoint; from a different midpoint adjacent to a use its half-edge to a. Then delete e. These use at most two different F-edges and leave the protection connected, contradicting failure. Consequently
```text
d_F(V(F) minus B(K)) ≥ t + ceil(d_P(W)/2) − u,
d_F(B(K)) ≥ t.
```
The latter follows because d_R(K)≤d_F(B(K))+2|E_F(B(K))|≤2d_F(B(K)). Here degree of a family is the sum of incidences, not cut cardinality. The first inequality counts visible half-edges on the uncovered branches, not just original F-edges; both halves of an original edge could contribute if the two branches are uncovered.

**Two branch vertices.** A spanning protection K_{2,m} with m≥3 is impossible regardless of the number m of physical channels. This is the one-subdivision of m parallel edges, so it meets the preceding connectivity condition. If K contains any midpoint then B(K) contains both poles, contradicting the positive lower bound for its complement. Otherwise any single pole has degree m≤b_C−2≤2t−2 and cannot constitute the entire terminal SCC. Thus K contains both poles, again a contradiction. The case m=2 is a spanning cycle, already excluded. This rules out a high-rank family whose shortest cycles have length four and whose minimal bridgeless spanning subgraph may have a large edge count.

**Three branch vertices.** B(K) has at least two members: otherwise K cannot contain a midpoint and its protected degree is at most the degree of one branch, which is at most |E(F)|≤2t−1. Thus there is at most one uncovered branch and its degree must be at least t+ceil(d_P(W)/2)−u. In particular if the core's maximum degree is less than $t-\lfloor2u/3\rfloor$, the protection is impossible. To get this stated form, total protected size is $2|E(F)|+u<4t$ under b≤2t+1, so there are at most three terminal SCCs. Assign exterior bricks to terminals they reach, choose a group carrying at least 2u/3 protected incidences, and use its predecessors as W. The sharper bound with the actual chosen group degree is available without using this averaging.

## Two poles with short and long channels

Let R consist of m≥3 internally disjoint paths from pole a to pole b, with no direct ab-edge, each path of length two or three. Let l count length-three channels. A terminal SCC K that can reach both poles using at most one half-link from some brick of K to each (the two starting bricks may differ) rules out all end-edge returns: for a designated depart at a pole, arrive by a different channel from the one being departed, or use the empty arrival when the start is already the pole or the departure's adjacent midpoint. The only arrival step that can use the departure's channel is itself adjacent to the departure edge, where a zero-length route suffices. With at least three channels, removing at most one edge in each of at most two channels preserves a–b connectivity. Consequently only the l middle edges of long channels can be visible to W.

In fact every such protection is excluded, including one-sided terminal SCCs. First suppose that every terminal reached by an exterior brick covers both poles. In this case the entire protection is excluded even when the l middle slots are bad. Since b_C=m+l+2, we have $u\le2t-m-l-2$, and |P|≤2t+m−2<4t. If at most two terminals occur, choose an exterior group carrying protected degree at least u. Then at least $t-\lfloor u/2\rfloor\ge (m+l+2)/2> l$ R-edges see its predecessors (the inequality applies to integer counts). If there are three terminals, |P|≥3t implies m≥t+2. This gives u≤t−l−4, and choosing a group with degree at least 2u/3 yields at least $t-2u/3>l$ visible host slots. Either count contradicts the l bad middles.

Now suppose an exterior brick can reach a terminal K covering only pole a. Each entry covers at least one pole, so K consists of a and k first internal vertices of long channels on a's side. Indeed no short midpoint or b-side vertex could belong, and without a the protected degree sum is at most 2l<2t because m+l≤2t−2 and l≤m. Thus (m+2k\ge2t). Take W to be the predecessors of an exterior brick that reaches K. No a-end is visible to W, since it can leave directly from a, and no middle slot incident to one of the k vertices can be visible either (leave from that actual endpoint). Therefore the only possible host marks are b-end edges and the l−k remaining middles. If at most one b-end is visible, reverse reserve would give
```text
t−u ≤ 1+l−k, hence 2t ≤ u+l+m/2+1.
```
But m+l+u≤2t−2 from b≤2t+1 and at least one exterior component, a contradiction.

There are then at least two different channels whose b-end slot is visible to W. Let W_b be all predecessors of b in the fully protected digraph. K is disjoint from W_b by terminality. No protected slot f incident to K can see its predecessor set: release f to reach b, then a W-visible b-end e in a *different* channel (one of the two is available), and follow the return via W and the exterior brick. Each release uses a different channel, and R stays connected, giving a mixed SCC. Now d_P(W_b)≥m because W_b contains the pole b of degree m. Only the m b-ends and l−k remaining middles are wholly within O, so reverse reserve for W_b implies
```text
t + m/2 ≤ u + m + l − k ≤ u + m + l − t + m/2.
```
Again this would require 2t≤u+m+l, impossible. This completes the exclusion of **all** spanning two-pole protections with at least three channels of lengths two or three, including the unequal or one-sided terminal cases. The proof does not assert that length-four channels can be treated the same way.

The standard non-disconnecting path problem is discussed by [Kobayashi–Nagano–Otachi](https://arxiv.org/abs/2202.09718). The present test uses physical marked half-edges and the Hall reserve, and no general claim about arbitrary graph subdivisions is made.

## Replay

The standalone checker tests 18 whole-reserve supports and all 87,772 proper cuts in them. It includes four one-sided terminal fixtures where every marked b-end is bad from every entry in that terminal, then checks the alternative two-slot return via predecessors of b. It also checks 69,202 feasible one-sided arithmetic shapes and 964 direct end-entry tests. The finite checks are not premises or independent review.

## No even spanning protection of cycle rank three

For an **even** bridgeless spanning protection R of the terminal host, the necessary edge budget strengthens to
```text
|E(R)| + u ≥ 2t+3.
```
In particular every even spanning protection of the host has cycle rank at least four when the total brick width is at most 2t+1. This rules out an arbitrary four-channel theta protection, regardless of channel lengths; the proof below is not restricted to theta graphs.

Assume equality at the preliminary budget |P|=2t+2. The case t≤2 has no disconnected support in the width range by the earlier width theorem, so t≥3. There are at most two terminal SCCs under this protection. Choose an exterior reach group of maximum protected degree, so β=ceil(d_P(W)/2)≥ceil(u/2). Write r=|δ_R(K)|/2, a=d_R(K)/2−t, and h=2−r−a. Since β≤h and r≥1, u≤2. As before j≤h−β invisible O-edges are not W-visible. We may keep all R edges except the chosen two releases; none of the additional actual quotient edges need survive.

**Cut size two.** K and O each induce a connected graph. Here h≤1, so if O has a cycle it has at least two visible edges. Their endpoints have protected half-degree sum at least three, whose predecessor reserve forces a protected K-incident edge seeing them (only t+h≤t+1 slots are away from K). Release it and a visible edge on the cycle. If O has no cycle, then K must have a cycle: an even connected protection with two trees and two cut edges has cycle rank one and is a spanning Hamilton cycle, already excluded. For the predecessor set of good O endpoints A the reverse count is at least 2t−u+β+1, as in [the series width argument](SEPARATOR-SERIES-WIDTH.md), so at most u−β+1≤2 protected slots are invisible to it. Some edge on a K-cycle is therefore visible; release it and an incident good edge at the reached A vertex. Either pair is safe by the cycle avoiding the other slot.

**Cut size four.** Then r=2, a=h=β=u=0. Every edge in O is visible to W, and O has t such edges. The set A of their endpoints has d_P(A)/2≥t+1: d_P(O)=2t+4, and at most one O component can be an isolated vertex (each component uses at least two of the four protected cut edges, and at least one has edges). Such an isolated vertex has protected degree two. Thus at most one protected slot is invisible to predecessors of A. If K has a cycle, use a visible edge on it and a return in O. If O has a cycle, use its endpoints and reverse reserve exactly as for cut size two.

It remains that both sides induce forests. Since R has b_C vertices and 2t+2 edges, and the cut has size four, b_C is 2t−2 plus the number of forest components on the two sides. The exterior is nonempty and b≤2t+1, so b_C≤2t. Therefore K and O are both trees. If the O-tree has a vertex v of internal degree at least three, all its incident O-edges are visible to W. The predecessors of v force a visible protected edge f incident to K (at least t+2 slots see them, with only t away from K). At most two bridges of R−f meet v, so use one of its three O-edges as the second release. This is again safe.

Otherwise O is a path. At its ends the numbers of incident cut links are positive odd integers (internal degree one), and at its internal vertices they are even. With four cut links, their pattern is either three at one end and one at the other, or one at each end and two at a single interior vertex. Pick f at the end with three in the first pattern, or at the marked interior vertex in the second. Deleting any O-path edge separates O into two subpaths each with a cut link to the connected K-tree, and the side having f has at least one **other** cut link (in the second pattern it has an end as well). Thus deleting f and any one O-path edge leaves R connected. Every protected slot sees predecessors of O since d_P(O)/2=t+2 and there are only 2t+2 protected slots; release f to reach O, then use an incident O-edge to reach W and close the mixed return. This contradiction establishes the stronger even budget.

The path-side safe pairing calculation was replayed on 276 four-cut templates and 880 paired edge deletions (both the 3+1 endpoint and the 1+1+2 interior cases).
