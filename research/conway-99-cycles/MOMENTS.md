# What the joint moments admit

This is a negative test for the [path-count approach](README.md). It concerns a particular *count assignment*, with no claim that any graph realizes it. The assignment is the [Davis 48-cut point](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/research/grids-and-triangles/triangle_projector_order_ten.md) with no triangular prisms. No exclusion of other values of the prism count is assumed.

## Keep the two diagonals together

Index the vertices of each square cyclically modulo four. Let $s_i$ denote the marked pentagon count at the two-edge path centered at $i$. Triangles disjoint from the square contribute in two ways. The support of a vertex means its set of neighbors on the square.

* $m_i$ counts triangles with three singleton supports at $i-1,i,i+1$.
* $e_i$ counts triangles with singleton supports at $i,i+1$ and the two-point support $i+2,i+3$. There can be at most one. The double support determines the tip. Its other neighbor in the neighborhood of each of $i,i+1$ is unique, by the two-common-neighbor rule.

Then $s_i=m_i+e_{i-1}+e_i$. Indeed the tip that sees the middle of the marked path cannot also see the opposite corner since that diagonal already has both its common neighbors. Each of the two other members of its triangle sees one end of the path. At most one also sees the opposite corner, since the two tips at that corner cannot be adjacent. Conversely each triangle of either kind gives the indicated marks.

In the prism-free case $m_i+m_{i+1}+e_i\le 9$. Between the ten private neighbors of $i$ and the ten of $i+1$ there is a matching with nine edges. Start with the twelve-edge matching across $i,i+1$ after omitting their shared tip. The other two corners use one matched edge, and the two remaining tips at these corners use two different matched edges since they cannot form a prism. Each counted triangle uses a distinct private matching edge.

Write $q_0,q_1$ for the unmatched-tip counts of the two nonedges, indexed so $q_{i\bmod 2}$ refers to the endpoints of the path centered at $i$. In the table, products at neighboring or opposite indices count unordered pairs, once each, and a sum runs over all squares and all indicated indices. For mixed products an incidence means $m_i$ with $e_{i-1}$ or $e_i$.

| Observable | Value |
| --- | ---: |
| Squares | 2079 |
| Sum of $e_i$ | 486 |
| Products of neighboring $e$, opposite $e$ | 106, 83 |
| Sum of $m_i$ | 7344 |
| Mixed products, incident and nonincident | 772, 1179 |
| Sum of $m_i^2$ | 14094 |
| Products of neighboring $m$, opposite $m$ | 8972, 5263 |
| Sum of $q_0+q_1$ | 4158 |
| Sum of $q_0^2+q_1^2$ | 12742 |
| Sum of $q_{i\bmod 2}s_i$ | 12036 |

The last product needs only ten vertices even though starting from the full square would suggest eleven. A $q$ occurrence needs the nonedge and four more vertices. An $s$ occurrence needs that nonedge, one common neighbor and three more vertices. The second common neighbor is uniquely determined and need not be counted. The $s$ variables have total 8316, sum of squares 16822 and sum of products over opposite corners 6714.

[An integer allocation](allocation.txt) realizes these thirteen entries simultaneously. The four fields in each row are the positive multiplicity, the four $e$ digits, the four $m$ digits and the two $q$ digits. The rows need not be individually extendible to graphs. In particular this only rules out contradictions using the displayed moments, the per-square bounds checked below, and arithmetic consequences of those inputs. There is no assignment of overlapping actual squares to common vertices here.

## Exact replay

Run `python3 moments.py` to check all rows against the table. To reproduce the input side as well, install `pynauty==2.8.8.1` and give the [checker](moments.py) two arguments, in order.

1. [Davis's induced graph catalogue generator](https://raw.githubusercontent.com/1337isnot1337/conway-99/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/workspace/subgraph_counts.py).
2. [The rounded counts](https://raw.githubusercontent.com/1337isnot1337/conway-99/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/logs/moments-and-counts/prism-zero-order10-all-flags-x521-face-loop01-round0-rounded-counts.json).

Both inputs are hash checked. For each of the 48,965 types, including the empty graph, the catalogue records an unlabeled count. A product contributes its multiplicity inside the type times that count exactly when the union of its supports exhausts the type. This gives every occurrence once, with no additional automorphism factor. The reconstruction also checks 180,445 original equations. It does not replay the process used to find the assignment.
