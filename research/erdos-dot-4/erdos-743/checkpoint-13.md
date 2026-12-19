# Checkpoint 13: a linear number of swaps to create a common leaf

For every odd n=2h+1≥5 start with the common-endpoint Walecki
path packing from checkpoint 03 and perform the h−1 terminal
exchanges of checkpoint 07, one for each complementary path
pair of lengths e and n−e with e≥2. Each pair still forms a
Hamilton cycle with split endpoints. The h−1 new endpoint
pairs (a_e,b_e) have all a_e distinct and all b_e distinct.
Moreover 0 and ∞ occur only in the untouched pair e=1.
Hence every vertex is a split endpoint in at most two pairs.

For a vertex v, both paths of a complementary pair meet v if
it is a split endpoint; otherwise exactly one does. Thus the
deficiency from checkpoint 12 is
    d(v) = h − number of pairs split at v ≥ h−2.
An elementary legal two-edge exchange changes d(v) by at most
one: if both traded edges hit v, incidences in each of the two
colors are unchanged; if exactly one hits v, one color loses
one incident edge and the other gains one. One unit is also an
upper bound on the improvement of min_v d(v) in that step.
A common leaf therefore requires at least h−2 exchanges from
this exact packing, regardless of whether intermediate states
improve, worsen, or preserve the minimum.

Conversely reversing the h−1 known exchanges recovers the
Walecki common-endpoint packing, which has two common leaves.
Thus this family has distance between (n−5)/2 and (n−3)/2
from the common-leaf property. The gap is only one move.
This bound concerns reconfiguration of a specified packing,
not existence of a packing or of a common-leaf packing.
The two-edge exchange graph can contain paths requiring a
linear number of steps despite the prescribed trees being
only paths. This is complementary to the strict local
descent trap for mixed shapes in checkpoint 12.

Adjoining a new spanning star at its own new center freezes
the new color under all elementary moves (CP12), so the same
bounds hold at even order N=n+1 for the paths plus one largest
star. No new center can be a common leaf because it misses
all old colors. This gives a family at every sufficiently
large order, without assuming a conjecture about which finite
distance within the one-move gap is attained.

A separate capped search from 80 greedy-generated exact packing
snapshots per order at n=7,8,9 found paths to a common leaf in
80, 66, and 33 cases, respectively; all others hit the 2,000-state
budget. No closed component with no common leaf was found.
The truncated cases give no negative certificate.
