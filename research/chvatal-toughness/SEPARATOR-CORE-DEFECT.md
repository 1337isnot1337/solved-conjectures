# Long-channel and degree defects in a protected core

**Scope.** This is a completed structural bound in the balanced complete-interface model under total brick width at most 2t+1. It extends the [subdivided cubic calculation](SEPARATOR-CUBIC-CORE.md) to arbitrarily long channels and noncubic 3-edge-connected cores, with explicit penalties, not an unconditional exclusion of every such core. No independent review, priority claim, or resolution of Chvátal's toughness conjecture.

Suppose a failed terminal host has a spanning protection R obtained by replacing each edge of a loopless 3-edge-connected multigraph F by an internally disjoint path. Paths of length one are allowed; R is simple as a subgraph of the brick quotient. Write h for the number of hubs, m for the core edges, d for the direct channels (length one), J for the number of internal vertices, s=J−(m−d) for the number of middle edges (both ends internal), and e=2m−3h for the nonnegative degree excess of the core. Let u be the exterior tree-edge count and sigma=2t−h−J−u≥0. Then |P|=m+J+u.

As in the [protected-host argument](SEPARATOR-BRIDGELESS-HOST.md), each terminal SCC lies in the host and carries at least 2t protected degree. There are at most three since the actual host quotient is (2,3)-sparse and |P|≤2(h+J)−3+u≤4t−3. Assign every exterior brick to a reachable terminal. For a group with maximum protected degree let K be its terminal, W its predecessors, and beta half the group's protected degree rounded up. Thus ceil(u/3)≤beta≤u, and reverse reserve gives at least q≥t−u+beta marked host slots seeing W. The disjoint groups cover all 2u exterior incidences.

**Necessary alternative.** Either s≥t−u+beta, or failure forces
```text
2d+s+2e ≥ 4 eta + 2 + 3 beta − u + 6 sigma,
```
where eta is the number of protected slots incident to K minus t. Always eta≥1 in this second branch, and eta≥2 if K contains a hub, or if s≤t−2. In particular if eta≥2 and the long-channel branch does not apply, failure requires weighted defect 2d+s+2e at least 10, plus the exterior and width charges.

## Joint accounting of middle marks and terminal vertices

Use the same two-release operation as in the cubic proof. Breaking at most one edge per channel on two distinct channels preserves connectivity: the unbroken channels connect the hubs by 3-edge-connectivity, and the two remaining pieces of each broken channel attach to hubs. No mark touches K. Define Z as the hubs in K or adjacent to an internal K vertex. No marked edge touches Z: from a covered hub one may depart directly or arrive by a single edge on a distinct channel. If the arrival uses the departure channel, its K vertex is already the first internal endpoint of that departure slot and needs no arrival release.

Assume s<t−u+beta. Then q>s, so some mark touches a hub outside Z and Z is proper. If Z were empty, the K internal vertices on each nondirect channel would omit the near vertex at each end, giving at most its number of middle edges. Thus K would have at most s<t such vertices and protected degree less than 2t, impossible. Let z=|Z|, kappa be its core cut size (at least three), e_Z its total excess over cubic degree, and x the number of marked middle slots.

Let y be the total number of internal vertices in K. On a nondirect channel with j internal vertices, write y_i for its K count and x_i for its marked middle count. If both end hubs belong to Z, y_i+x_i≤j since marks form a forest on the internal vertices outside K. If at least one end is uncovered, there is at least one internal vertex outside K and the forest there has at most j−y_i−1 edges, so y_i+x_i≤j−1. Counting over channels (the direct ones contribute zero) gives
```text
y+x ≤ |E_F(Z)|+s = (3z+e_Z−kappa)/2+s.
2t ≤ d_R(K) ≤ 3z+e_Z+2y.
z ≥ (2t+2x−2s+kappa−2e_Z)/6.
```
This joint count matters: a middle slot spent on a mark cannot simultaneously pay for terminal degree.

Assign each of the q−x marked nonmiddle slots to an incident uncovered hub, choosing either one if both are hubs. Let B be the hubs assigned at least two marks. Let r=|B| and e_B their total excess. Every other uncovered hub gets at most one mark, so q−x≤h−z+2r+e_B. The assigned marks at any rich hub have distinct channels. All K-incident slots are therefore invisible to Pred(B): release to a reached rich hub and then take a marked departure on a different channel. The empty B case is covered by reverse reserve at W. It follows that
```text
d_P(B)/2 = (3r+e_B)/2
         ≥ 3(q−x−h+z)/4 − e_B/4
         ≥ t−3h/4−3(u−beta)/4+kappa/8−s/4−x/2−(e_Z+e_B)/4,
t + d_P(B)/2 ≤ |P|−(t+eta).
```
The first inequality uses the assigned mark count, not an assumption that all eligible destinations are on the core. Combining and substituting 2m=3h+e and sigma gives the sharper exact form
```text
2d−s+2x+e+e_Z+e_B ≥ 4 eta + kappa/2 + 3 beta − u + 6 sigma.
```
Since x≤s and Z is disjoint from B, e_Z+e_B≤e, proving the stated rounded alternative.

For the eta bounds, the proper nonempty K cut in R has at least two edges. If K contains a hub, the actual hub family of K is also proper (Z is proper), so at least three different channels cross, giving at least three R cut edges and eta≥2 by rounding. If K has no hub, its induced edges are middle slots and disjoint from marked middle slots. At least 2t−(s−x) protected slots then touch K, giving eta≥t−s+x. This proves also the stated eta≥2 when s≤t−2.

## Attribution and scope

The elementary two-edge safety is a cut-class fact, consistent with [Pritchard–Thurimella](https://arxiv.org/abs/cs/0702113). The new bookkeeping is within the physical-slot Hall-reserve model, not an assertion that general tough graphs admit these cores. The [asymptotic result of Christoph, Hunter and Sudakov](https://arxiv.org/abs/2609.30165) produces cycles of length (1−o(1))n at polylogarithmically increasing toughness, not a fixed toughness threshold for a Hamilton cycle. A general terminal host can have weighted defect above this bound or fall into the first branch.

## Replay

Run `node check_core_defect.js`. The checker replayed 464 subdivided core profiles, 16,284 literal distinct-channel deletion checks, 60,320 terminal/mark masks, and 167,716 integer arithmetic profiles. These are finite audit supplements, not premises of the theorem.

## Refined charge for marked internal intervals

The loss term for middle marks can be reduced using the [joint cut-pair reserve](SEPARATOR-JOINT-SERIES-RESERVE.md). On channel i, number its marked middle edges x_i and their nonempty path components c_i; their endpoints number a_i=x_i+c_i and all have protected degree two. Let f_i count protected channel slots touching K. Define Lambda as the sum over channels of max(0,a_i−f_i). Then both the sharp and rounded inequalities above hold with an additional 4 Lambda on their right-hand sides.

To see this, choose any set I of first-release channels. Use the predecessors of the rich hubs B together with the middle marked endpoints on channels not in I. These endpoint families and B are disjoint. Every K-incident slot on a channel in I is invisible to the chosen predecessors: at a rich hub select a different tagged channel; at an internal marked endpoint its channel is already outside I. Thus reverse reserve simultaneously charges t, the half degree of B, every a_i outside I and every f_i in I. For an empty target family the same numeric bound follows from reverse reserve at W. Choosing separately for each channel the larger of a_i and f_i yields the stronger inequality. This refinement is helpful precisely when marks on some long channels substantially outnumber the K-touching slots there; it does not remove the large-defect branch in general.
