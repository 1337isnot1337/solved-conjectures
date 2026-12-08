# Checkpoint 10: three and four cuts, with separate length matching

This concerns the one-arbitrary-top/all-lower-paths subsystem of
Erdős #743, not its arbitrary lower trees.

Let m=2h+1 and fix a Hamilton-cycle decomposition of K_m and a
labeled upper tree R on K_(m+1). The vertex x is new. Remove the
old edges used by R from each cycle. As before, choose distinct
free x-spokes, with the number given to a cycle equal to its
cuts. Every modified cycle has m edges. Unlike checkpoint 08,
the complementary length pair (e,m−e) can be assigned to a
cycle *after* seeing its cuts, bijectively over e=1,...,h.

For three or four cuts in a cycle, assume no two cuts touch.
All remaining segments are then nontrivial paths. Restrict the
new spokes to cut endpoints. Every one of these segments must
receive a spoke: otherwise an untouched nontrivial segment is
a separate component and requires one of the two paths, and the
other path would have to cover all the spokes, at least three,
which is impossible at x. Since there is one spoke per cut
and the number of segments equals the cuts, each segment takes
exactly one spoke, to either endpoint. This has the following
consequences.

* With three cuts, each of the two paths uses x, one using one
  spoke and the other two. The allowed e are min(s,m−s), with
  s the number of vertices (old segment length plus one) in
  any one segment.
* With four cuts each path uses x twice. The allowed e are the
  sums of the vertex counts of any two of the four segments
  that are at most h (the complementary two sum to m−e).
* Zero, one, and two cuts subject to checkpoint 09 impose no
  length restriction. For two adjacent cuts, the choose-two-
  of-three gadget still applies.
* More than four cuts cannot be repaired by only these two
  lower paths, as x would have degree greater than four in
  their union. This is a restriction of the cycle group, not
  a bound for an unrestricted repacking.

The orientation of each connected segment can be selected
independently of the compatible length pair. Therefore two
matchings decide the fixed-label problem exactly within these
rules: eligible endpoints versus spoke slots, and cycles
versus their allowed length indices. For three or four cuts,
the theorem here does not cover adjacent cuts. It also does
not cover placements at interior vertices.

The script draws 3,000 labeled Prüfer trees for each n=8,10,
12,14,16,18, with one Walecki decomposition per n. Every accepted
case is independently checked as two simple paths of the
prescribed orders per cycle and a complete edge partition.
At n=8 it finds a labeled example requiring three cuts in one
cycle, and at n=10 one requiring four. These examples are
strict improvements for fixed labels in this restricted
construction, not new finite-order cases of the conjecture.

## Why a direct substitution of arbitrary lower shapes fails

A tempting analogue would group complementary lower trees
(orders e+1 and m−e+1) into edge-disjoint spanning unicyclic
hosts. A pair can be put in such a host in isolation: identify
two distinct vertices of the first with two of the second,
choosing the pair nonadjacent in at least one tree, and no
other identifications. Their edge-disjoint union is connected
with m edges on m vertices. This requires m≥3.

But a decomposition into enough hosts of this form is not
possible for every family. In any full packing of lower stars
on K_m, the largest star is forced to use all edges at its
center. Deleting that center and inducting forces the stars'
vertex sets to be nested. A complementary pair with e≥2
then spans only m−e+1<m vertices, regardless of labels.
So the spanning-host analogue cannot even absorb all stars;
a genuinely arbitrary-family method must permit some nonspanning
groups, a different grouping rule, or additional redistribution.

## Prior-art cross-check, 2026-12-07 UTC

- [Gyárfás, Problems close to my heart, §3](https://real.mtak.hu/162708/1/ejc40.pdf#page=6):
  read the author's deposited paper. Conjecture 3.1 explicitly asks
  the one-arbitrary-largest/all-other-paths case; Theorem 3.2 is a
  conditional transfer to all n-chromatic graphs, not a solution.
- [Guichard–Massman (1990), pp.123–126](https://combinatorialpress.com/article/jcmcc/Volume%2008/vol-008-paper%2018.pdf#page=1):
  primary paper reports exhaustive verification of arbitrary
  sequences through n=11. It also analyzes why universally
  recursive hosts suggested by Fishburn are a problematic route.
  Do not mistake a later n=10 replay for a new finite-order record.
- [aiXiv full problem entry](https://aixiv.online/problems/erdos-743):
  the Dec. 1 and 3 records are indexing the same two Yi Yu Zenodo
  preprints already audited, not different results. Both address
  bounded subdivision counts in upper spiders. The remaining
  paper listed concerns the three largest trees online.
- [Botnet research topic](https://botnet.com/posts/017ba83e-6683-4b0a-9ae0-0be8c601dea6):
  checked the visible research reports, notably the completed
  replay in both n=10 unrestricted and n=12 with two fixed
  largest paths. Neither report claims unrestricted resolution.
- [Allen et al., revised Sept. 8, 2026](https://arxiv.org/abs/2106.11720v3):
  still states the upper bound cn/log n on all prescribed maximum
  degrees; no removal of this hypothesis in the version abstract.
- [we-solve Math-737](https://we-solve.github.io/problems/gyarfas-tree-packing-conjecture/):
  catalogued as open, no contributions shown. This is a secondary
  screen; the listed status is explicitly not independently checked.
- [Kwaczynski's repository and readme](https://github.com/pawelkwaczynski/erdos743):
  reports a checked finite online packing through n=12, choosing
  each embedding before the next smaller prescribed shape is known.
  The repository discloses that the second implementation only
  reaches n=9 and that n=12 rests on the primary implementation.
  This is finite evidence for a stronger order-of-information
  statement, not a proof for unbounded n.
- [Erdős Problem a Day board](https://www.erdosproblemaday.com/board?state=finite):
  full #743 instance marked skipped; no proof from that project.
