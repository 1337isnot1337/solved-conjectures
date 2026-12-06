# Seven distinct port owners beyond the common neighbor

Let a least nonfull four-pole with four-edge-connected cap G have ordinary order m and two double port owners v,w. Suppose v,w share an ordinary neighbor x. Delete v,w,x to obtain a seven-port graph Z. Its ports are a,b from v, c,d from w, and r,s,t from x. **All seven ports of Z have distinct ordinary owners.** In particular there is no ordinary triangle containing x and either v or w. The graph Z also contains an odd cycle, so deleting these three marked vertices cannot make the least four-pole bipartite.

The minimum first counts ordinary vertices, then ordinary edges. The ordinary graph is simple, every ordinary vertex has degree five counting ports, and every nonempty proper set of ordinary vertices has boundary at least five in the original cap. A five-shore away from the cap with at least two ordinary vertices on both sides has order at least $`m/2`$ and forbids exactly one of its five minority positions. Two distinct such shores are disjoint. [Five-shore theorem](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#orders-defects-and-crossings-of-five-shores). [Common-owner reduction and single-zero witnesses](A-MISSING-SIX-PORT-EXCHANGE-REQUIRES-COINCIDENT-OWNERS.md).

## The seven-port support forces an ordinary separation

Take signs outward from the indicated fragment. Up to simultaneous reversal a zero-sum seven-tuple of nonzero ternary currents has five majority signs and two minority signs. Write $`ab`$ for the minority pair at those two labels, and likewise for the other pairs. The pairs $`ab,cd,rs,rt,st`$ are all absent on Z. In the first two cases the three signs on the edges to x agree. Add x back and give its ports to v and w opposite signs, matching their respective old pairs. This would realize the forbidden six-trace constant on each original triple with opposite signs between them. For one of $`rs,rt,st`$, the four old ports are positive and two of the three signs at Z toward x are negative. Set both new external signs at x positive, giving a conserved quintic vertex and the forbidden all-positive six-trace.

Suppose after relabeling that $`a,r`$ share owner y, so $`v,x,y`$ form a triangle. The labels $`a,b,c,d`$ have distinct owners: a second common neighbor of v,w is excluded, and the ordinary graph is simple. The labels $`r,s,t`$ likewise have distinct owners. Swapping $`a,r`$ preserves every vertex equation. Consequently **all six minority pairs between** $`\{a,r\}`$ **and** $`\{b,s,t\}`$ are absent.

For each two labels from $`\{b,s,t\}`$, wire that pair together. Leave $`a,r`$ exposed, attach the three remaining labels to a new quintic vertex and give it two external ports. Prescribe opposite signs at each pair of exposed ports. In any extension on Z, one of $`a,r`$ and one of the two wired labels must be minorities. This is a forbidden pair. The new four-pole has $`m-2`$ vertices, so its cap has a deficient cut.

For a proper ordinary split of Z let g be the number of ordinary edges across and k the number of its seven labels on one side. Both $`g+k`$ and $`g+7-k`$ are at least five, hence $`g\ge2`$. If a cut splits Z while separating the new quintic vertex from the new cap, their two mutual edges add to these two. When Z stays intact the contracted triangle has edge multiplicities two, two and three. Thus a deficient cut separates a proper nonempty set of Z from both new vertices. It loses two old incidences only if both wired labels belong to that set; all other labels still count. The original boundary was at least five and must equal five.

The choice $`s,t`$ gives a nonsingleton five-shore D in Z because they have distinct owners. At most one nonsingleton five-shore can lie inside Z: two disjoint shores of order at least $`m/2`$ cannot fit. At least one of $`b,s`$ and $`b,t`$ also has distinct owners, so using that pair shows $`b\in D`$ in the sense of its port owner. The five-cut already contains the incidences $`b,s,t`$, and its ordinary part has size at least two. It therefore has **exactly** these three ports and **exactly two** ordinary links to $`Y=Z\setminus D`$.

## The small side extends the missing pair

Call the two ordinary links $`i,j`$. The six-port graph Y has labels $`a,r,c,d,i,j`$ and order $`y=m-3-|D|\le m/2-3`$. Replace the two ports $`a,r`$ at their common owner by **one port** and join the five remaining ports to a fresh cap vertex. Every nonempty proper ordinary subset of Y previously had original boundary at least five; it loses one if it contains the common owner and zero otherwise. The new cap vertex has degree five. Its cap is thus four-edge-connected. Every minority position extends on this five-pole: a missing minority on y vertices would give a nonfull four-pole on $`2y<m`$ vertices with a four-edge-connected cap. [Two-copy conversion for a missing minority](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#two-conversions-from-five-ports-to-four).

Give the replacement port and both $`c,d`$ negative values. On $`i,j`$ give one port plus and the other minus, choosing as the positive link any one of these two labels that D allows as its minority. Such a choice exists since D forbids just one label. The five-pole on Y realizes this prescription, whose unique positive sign is the chosen link. Expand the replacement minus into plus at both $`a,r`$, using $`1+1=-1`$ in the ternary field. On D put plus at $`b,s,t`$ and reverse the two link signs. Its unique negative sign is the chosen, allowed link, so this five-trace extends on D. After gluing, every original port of Z except $`c,d`$ is positive. This realizes the forbidden minority pair $`cd`$, a contradiction.

It follows that none of the three owners of $`r,s,t`$ is among the four distinct owners of $`a,b,c,d`$. In particular the seven-port graph and the excluded vertices require at least ten ordinary vertices in this configuration.

## Odd cycles inside the remainder

If Z were bipartite, its classes A,B would have six and one of its seven ports, respectively: their port-count difference equals five times $`|A|-|B|`$ and is odd. Every minority pair containing the unique B port then extends. Give the other minority to any A port and delete its owner from A. The remaining classes have the same size. A perfect matching between them can be oriented from B to A, with all other ordinary edges oriented from A to B. Together with the prescribed outward majorities and inward minorities each A vertex has one incoming edge and each B vertex one outgoing edge.

If this matching fails, take a nonempty Hall-deficient subset S of the remaining A class and its full neighbor set N in B. If u ports lie at S then $`u\le5`$. Counting internal incidences gives
```math
 |\delta_G(S\cup N)|=5(|N|-|S|)+2u\le-5+2u\le5 .
```
The old cut bound forces equality, so all five cut edges are the five ports at S. This disconnects the ordinary graph Z: the removed A vertex is outside the nonempty $`S\cup N`$. This contradicts its ordinary edge connectivity of at least two. Every one of Z's seven labels has a forbidden partner by the first section, so the bipartite case is impossible.

The distinct-owner and odd-cycle conclusions constrain the remaining common-neighbor case. Whether a least nonfull four-pole with this configuration exists remains open.
