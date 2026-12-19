# Checkpoint 07: Linear lower-color recourse and complementary-path resplitting

Generalize the four-center construction in checkpoint 06 to even k≥4
centers in a path, with r≥3 length-two arms per center. The prescribed
top tree has n=k(2r+1) vertices and m=n−1 is odd, so start with the
shared-endpoint Walecki packing of K_m. Compare any extension into
K_n with the original edge colors, numbering lower paths by their
distinct orders. Allow arbitrary old–old transfers. Let L count
old-clique edges whose original and final colors are distinct lower
colors (ignore old-clique edges assigned the new top color).

Call a lower color dirty if any of the L direct transfers enter or
leave it. There are D≤2L dirty colors. Each lower color always has
its original edge count. Summing over dirty colors, all L direct
transfers cancel, as both their endpoints in the color-transfer
multigraph are dirty. Thus the number of old edges of dirty colors
assigned the top color equals the number of x-spokes assigned dirty
colors. It is at most 2D≤4L, since every lower color remains a path.

For clean colors, the original CP06 per-donor argument still applies:
if used, a clean donor can replace old edges only by spokes, must
lose exactly one old vertex, and contributes at most two edges.
Of the terminal edges of the prescribed arms, at most 2r+4 come
from clean donors losing an original common endpoint, by the same
charging on edges touching {0,∞} as in CP06; maximum core degree
is two regardless of k. For clean donors losing an interior vertex,
the Walecki wedge restriction bounds the terminal contribution by
r+2(k−1) if ∞ is a center, and by 2k+1 otherwise. The former is
at least the latter when r≥3. At least kr−1 terminal edges survive
deleting x, irrespective of its role. Thus
    kr−1 ≤ (2r+4) + [r+2(k−1)] + 4L,
or
    L ≥ max(0, ceil(((k−3)r−2k−3)/4)).

Taking k even and k,r→∞ gives L≥(1/8−o(1))n along this explicitly
parameterized family. This is an unconditional lower bound on
recourse needed to extend a particular lower embedding, conditional
only on there being a final packing. It is neither a lower bound
over the choice of initial packings nor a counterexample to #743.
In particular a bounded or sublinear number of extra direct
lower-color edge transfers cannot universally repair this induction.

## A tempting small repair is unavailable in the same family

Consider an equal-distance tail exchange between two lower paths from
one common endpoint, so both path lengths are preserved: cut both at
an internal vertex reached at the same distance d from that endpoint
and interchange tails. In these Walecki packings this move never gives
two simple paths.

Write q=m−1 and regard the other old labels as Z/qZ, with common
endpoints 0 and ∞. From ∞, at each distance d before the paths hit 0,
the two directions in cycle j visit j+f_d and j+q/2+f_d, where
f_d is the (d−1)-st entry of 0,−1,1,−2,2,… (indexing at zero).
All these labels are distinct across the paths. Thus no eligible
contact exists in this direction.

From 0, on a path of even length e the finite labels before ∞ are
0,e−1,1,e−2,2,…; on a path of odd length e their negatives modulo q
occur in that order. This follows by reversing the shorter direction
in the same Walecki formula, including the direct 0–∞ edge and the
maximum-length path. At a positive even distance 2s the two sign
classes have values ±s that are distinct because s<q/2. At an odd
distance, values from the two classes cannot meet modulo q since
the sum of their unreflected values has odd parity. Within a sign
class only even-distance contacts can occur. If shorter path length
e and longer E meet at 2s, their unreflected common label is s.
The shorter prefix contains e−s>s, but the longer suffix visits all
finite labels in [s,E−1−s], including e−s. The concatenation repeats
that vertex. This rules out both orientation choices of the exchange.

Do not infer general disconnectedness of packing reconfiguration:
unequal distances with extra cuts, more colors, or moving the shared
endpoints are not ruled out. The checkpoint 06/07 obstruction motivates
using such global trades or a less rigid lower embedding rather than
forcing one-step local induction on this particular host.

## A global supply of valid two-edge trades

The prohibition on equal-distance tail exchange does not extend to
trades that move the common endpoints. Let m=2h+1 and q=2h. Pair the
original paths of lengths e and E=m−e, for 1≤e≤h. The finite vertex
sets according to the formula above are signed intervals of sizes
e and E, with opposite signs. They meet just at 0: their positive
lengths excluding 0 sum to q−1. Both paths also contain ∞. Therefore
their union is a simple Hamilton cycle; different pairs use disjoint
edges. This recovers the cycle grouping directly from their orders.

For every e≥2, trade the terminal edge ∞a of the e-path for the
terminal edge 0b of the E-path. The e-path loses ∞ and gains b,
which was not on it. The E-path loses 0 and gains a, which was not on
it. Orders are unchanged and both resulting paths have endpoints a,b.
The a's are distinct across pairs because the original edges ∞a
are distinct; the b's are distinct for the same reason at 0.
Consequently performing all h−1 trades leaves 0 and ∞ as path
endpoints only in the untouched pair e=1, and every other label is
an endpoint of at most four paths. This uses 2(h−1)=m−3 direct
lower-color transfers. More generally each Hamilton cycle can be
resplit independently at any pair of labels at distance e along it.

This supplies an explicit linear-cost repair of *endpoint
concentration*, not an extension by the prescribed top tree. The
new obstruction question is whether resplitting can simultaneously
supply the necessary branching and spoke assignments. Within each
Hamilton cycle the two path lengths and the antipodal-like spacing
constraint on the chosen endpoints remain correlated.

The companion script checks the signed itineraries, complementary
pairing, trades, unchanged edge partition, endpoint bound, and
absence of equal-distance tail swaps for every odd m=3,…,99.
