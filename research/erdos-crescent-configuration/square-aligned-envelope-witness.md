# Aligned atomic squares pass the first-order rank envelope

**Erdős #217, issue #1188. Method boundary and finer-scale necessary condition.** The [weighted-cover rank envelope](square-atomic-weighted-covers.md) does not exclude all nontrivial square profiles. Here is a two-packet-per-cloud witness for that relaxation, and a bound on how much sharing must persist down to the actual packet width.

## An aligned two-packet witness

Use exact square coarse centers, normalize their horizontal and vertical axes to the coordinate axes, and in each limiting cloud put mass \(1/2\) at \((0,0)\) and \(1/2\) at \((a,0)\), with \(a>0\). First-order side and diagonal anchors within each band are equal. Orient the horizontal sides and both diagonals left to right. This model specifies directions, center anchors, packet positions and weights, not actual general-position points inside the packets. In the table, mass is normalized by \(m^2\), and ceilings on rank by \(m\). The entries for signed offsets combine the two signs for display.

| Band and offset class | Product mass | Weighted-cover ceiling |
| --- | ---: | ---: |
| Side, \(\pm a\) | 1 | 3 |
| Side, \(0\) | 3 | 6 |
| Diagonal, \(\pm a/\sqrt2\) | 1 | 3 |
| Diagonal, \(0\) | 1 | 6 |
| Internal, at distance \(a\) | 1 | 6 |
| Internal, at distance \(0\) | 1 | 6 |

At each signed side offset, the graph consists of one pair of mass-\(1/2\) packets on each of the two horizontal sides, giving cover weight one. At each signed diagonal offset there is one such pair on each diagonal, again giving weight one. At zero side offset, all packet vertices can be covered by the two clouds on one side of the coarse cycle's bipartition, of total weight two. A matching using the corresponding two opposite horizontal sides covers all eight packet vertices, so the minimum weight is exactly two. At zero diagonal offset there are four disjoint equal-packet matches, giving weight two again. Internal distance \(a\) gives one disjoint pair of packets in each cloud, with the same weight-two cover. At internal offset zero only same-packet edges are possible, so the degree-three constraint gives ceiling \(3(4)/2=6\). The internal rows use unordered product masses, including the \(1/2\) factor for same packets.

The aggregate envelope poses no obstruction: allocate the two signed-offset classes (combined mass two) within ranks \(0\le r\le2\), and the other classes within \(2<r\le4\), whose available rank-weighted mass is six. This respects the exact limiting rank measure \(r\,dr\), not just its total mass. More explicitly, order the four individual signed offsets first, of mass \(1/2\) each, then the four remaining rows; allocate consecutive intervals with endpoints \(\sqrt{2M}\), where \(M\) is cumulative mass. This is a genuine feasible assignment for the stated scalar relaxation. It does not satisfy or model exact isosceles counts.

## Sharing down to the finite packet scale

In a finite balanced separated square, suppose each cloud is covered, except for \(o(m)\) points in total, by finitely many packets of radius at most \(R_m\) about chosen representative points. Assume \(R_m=o(D_m)\) and that the retained clouds have center-scale radii \(o(D_m)\), where \(D_m\) is the coarse diameter. Do not assume a specific first-order profile. For any exact cross length \(\ell\), call a cloud pair compatible if it has a pair of representatives, one in each cloud, whose distance differs from \(\ell\) by at most \(2R_m\). The tolerance is exact by the triangle inequality, since packet edges move both endpoints at most \(R_m\).

At least \((3/2-o(1))m^2\) retained cross edges use lengths compatible with two disjoint cloud pairs. Indeed the cross pairs contribute \((6-o(1))m^2\) retained edges. Choose an integer \(B_m=3m+o(m)\) large enough to bound three times the largest cloud size plus three times the number of omitted points. This is a uniform bound on any exact color whose retained cross edges all touch one common cloud: other retained internal edges are absent by coarse band separation, and edges incident to omitted points contribute at most three per point. The global prefix through \(B_m\) carries only \((9/2+o(1))m^2\) edges. A remaining cross color has an actual retained cloud-pair collection with no common cloud. It is contained either in the side cycle or in the two diagonals. In either graph this entails two disjoint pairs, and they are compatible by definition. This proves the claim (in fact it proves both pairs are used, not merely compatible). In particular their packet representative lengths agree to within \(4R_m\).

Thus even the explicit aligned witness needs sharing that persists far below its first-order separation. Splitting all opposite-pair packet lengths by more than \(4R_m\) at a finer scale would kill such a realization. The calculation gives no reason the sharing must split: in the exactly symmetric toy positions several of the representative lengths agree identically, even at higher order. An obstruction for those symmetric arrangements must use additional within-packet geometry or exact incidence constraints. The unrestricted crescent problem remains open.
