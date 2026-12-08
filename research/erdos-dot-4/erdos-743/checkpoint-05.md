# Checkpoint 05: flexible vertices and component matching

Let a lower packing and a labeled proposed top tree R on V∪{x} be fixed.
Let B be vertices v∈V with xv not in R. For each lower donor T define
F_T=E(T)∩E(R), automatically excluding x-edges. Ignore T if F_T is empty.
For every other T, form a left vertex for each component C of T−F_T,
including isolated old vertices of T. On the right are the spent-spoke
vertices B and one private dummy d_T per used donor. Connect C to d_T
iff C is a singleton. Connect C to v∈B iff v∈C and using v is allowed
as the root of retained component C. With all roots unconstrained this
is the exact model for restoring donor connectivity and order but not
shape. A perfect matching assigns the dummy to the one disappearing old
vertex and assigns each real spoke to one surviving component. The two
sides have equal size because ∑|F_T|=|B|.

For path donors the model enforces shape exactly by immediately rejecting
|F_T|>2 and requiring deg_C(v)≤1 (attachment at a component endpoint).
Resulting components are paths; joining one or two of them to x through
endpoints makes a path. Thus existence for all-path donors and any fixed
labeled top tree is decided by one bipartite perfect matching; Hall
deficiency gives a short certificate of failure. This says nothing yet
about existence of a good labeling of arbitrary R.

For arbitrary donors, suppose a role z_T for x is selected in each
original donor T. Split T−z_T into the multiset of rooted branches
(type determined with root at the old neighbor of z_T). Within each
retained C the chosen spoke endpoint v determines rooted type (C,v).
In this special setting, for a fixed unrooted C the type of (C,v) varies
by v, but the list of possible types is the same for every copy of C.
Need choose one root per C and meet per-donor rooted-type quotas while
also assigning globally unique spokes and one singleton omission.
Do not call this ordinary bipartite matching: the rooted-type quotas
add coupled constraints. Explore whether tree center/centroid supplies
canonical roles that collapse each donor's quotas to incidence edges.

The augmenting-path implementation tests every possible top shape of orders
6, 8 and 10 against the fixed lower all-path packings on 5, 7 and 9
vertices with two common endpoints from checkpoint 03. Counts:
6, 23 and 106 shapes, all extension witnesses found. The script generates
representative unlabeled trees by leaf attachment, searches old labelings and
root orbits, and independently verifies the requested top shape, each
unchanged donor shape, and the partition of the complete graph. This is
evidence to continue investigating flexible assignment, not evidence that
every lower packing supports every top shape. Next: check mixed lower
shapes by replacing the ordinary matching with rooted-type constrained
choices and actively search for a fixed-packing obstruction.

## Additional exact-scope audit

- The Justin Sun Prize search by number found [#4327](https://github.com/TheJustinSunPrize/awards/pull/4327), a September record-only note for the actual #743, not a proof. Searching by exact title separately found a mislabeled duplicate problem entry JSP-000611 with the same prose as #743. Read both proposed changes rather than dismissing by number. [PR #2728](https://github.com/TheJustinSunPrize/awards/pull/2728) expressly treats K3 only; its release/source are unavailable and its claimed change does not cover arbitrary order. [PR #3605](https://github.com/TheJustinSunPrize/awards/pull/3605/files) has only unrelated arithmetic theorem statements, not tree packing. No Lean runs.
- Omega's full dev recursive Git tree was truncated. The dedicated Problems subtree at c2262d24510e879dbf835823aee19cf44602ead4 returned untruncated without matching path aliases. LeeMarshall1113/ai-math-results main recursive tree was untruncated and its ten release bodies did not match the title, number or authors. These are searches of the available path and release metadata, not certificate audits.

## A universal positive extension: any fixed lower packing admits a double-star

Call a vertex flexible if every integer from 0 to its total degree
is a subset sum of its incident nonzero color-degrees. More generally
let c(v) be the sum of the longest greedy prefix of its incident positive
color-degrees in nondecreasing order: start at 0 and include the next
d exactly when d≤c+1. The included degrees (light) attain every sum
0,…,c(v); each excluded degree (heavy) is at least c(v)+2. Thus the
vertex is flexible exactly when no heavy degree remains.

**Lemma.** In a finite simple graph whose edge colors are forests, the
sum of the total degrees at flexible vertices is at least twice the
total number of nontrivial monochromatic components.

For each color T, let L_T and H_T be the light and heavy vertices with
positive T-degree; write k_T for the number of nontrivial components of
the color forest. Its degree sum is 2(|L_T|+|H_T|−k_T), so
`sum_{v in H_T}(d_T(v)−2) = 2|L_T|−sum_{v in L_T}d_T(v)−2k_T
≤ sum_{v in L_T}d_T(v)−2k_T`.
At each nonflexible v its first heavy degree contributes at least c(v)
to the left side across colors, and the rest contribute nonnegatively.
The sum of light degrees at nonflexible vertices is exactly the sum of
their c(v), so it cancels across the aggregate inequality. All degrees
at flexible vertices are light, proving the lemma.

Apply this to any prescribed lower decomposition of K_m for m≥2:
there are m−1 tree colors, so at least two flexible vertices. Pick
one v. A double-star on m+1 vertices has a pair of adjacent centers
with t and m−1−t other neighbors, for some 0≤t≤m−1 (including stars).
Pick whole donor stars at v from a set of colors whose degrees sum to
t. As in checkpoint 03, move their edges vw to the new color and give
each donor the replacement spokes xw. These spokes are distinct across
donors; x was absent in all old colors; each donor simply relabels its
v as x. The new color is exactly the double-star with centers x,v and
the chosen t leaves attached at v.

This is a fixed-embedding extension result for top trees of diameter
at most three. The classical all-stars-or-double-stars packing theorem
as reported in later work is related; no priority claim for this
strengthened fixed-packing formulation or the flexible-degree lemma.
This is not the full conjecture. For more than one pivot, choosing
local subset sums is not enough: the recipient neighbor sets may
overlap and a donor may need two distinct vertices exchanged for x.

The degree-sum bound is sharp: at every odd m≥3 in the shared-endpoint
path packing, exactly the two common endpoints are flexible. The others
have only incident color-degrees 2, so cannot attain 1. The companion
checker independently enumerates subset sums and checks each actual
double-star exchange in all 13,130 K6 lower packings modulo normalization
of the largest tree, and in the smaller orders.

For mixed lower shapes, use exact per-donor attainable sets of endpoints.
Enumerate a singleton component to disappear and one vertex in every
other component; keep its set only if the rebuilt color is isomorphic
to the original tree. Check if those sets can be chosen disjointly to
cover the spent spokes. This is a finite exact algorithm when the top
is labeled and is not the ordinary matching restricted to path donors.
For 30 seed-743 randomized K7 lower packings this method found and
independently verified all 23 eight-vertex top shapes per packing.
Sampling is not exhaustive over fixed lower packings, and no
general inference is made from the scan.

This checkpoint is for the full Tree Packing Conjecture, Erdős problem
743, but establishes only the stated lemmas and restricted extensions.
No claim of resolution, priority, or reservation.
