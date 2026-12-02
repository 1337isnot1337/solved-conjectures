# Atomic–diffuse separation and a mass bound for one circular shell

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). The [previous thin-limit analysis](atomless-limits-absolute-continuity.md) assumed an atomless projection. These constraints concern limits with atoms.

**Theorem.** In any compactly supported planar weak limit of normalized crescents (allowing deletion of a vanishing fraction of vertices), for each atom x, the entire limiting law is supported on a countable union of circles centered at x, allowing the zero-radius circle. Consequently:

1. A limit with at least two atoms is purely atomic.
2. A weak limit on a line or a circle is either atomless or purely atomic. In particular a thin-strip projection must be purely atomic or uniform on a single interval, by the earlier atomless theorem.
3. If a limit consists of a single atom of mass p and an atomless component on one circle centered at that atom, with both component masses positive, then
```math
2\sqrt{5}-4\ \le\ p\ \le\ 4/5 .
```
The first two conclusions only use a linear bound on the number of distinct distances and no four concyclic. The third uses the exact rank histogram and no three collinear.

## Radial support about an atom

Write mu for the limiting probability and fix an atom x of mass p. Push mu forward by distance from x, giving a radial probability law. Let B be the set of points whose radius is not an atom of this law. Suppose B has positive mass. Select disjoint subsets of the original vertices whose empirical subprobabilities, in the original size normalization, converge respectively to the point mass of weight p at x and the restriction of mu to B. Such selections exist by a finite-partition approximation: use finer finite partitions of a bounded region with null boundaries for mu, allocate to each of the two subsets in each cell the desired limiting mass times the size, and round down or remove the vanishing relative deficit where not enough vertices are available. For fixed partition the original contributions converge to the cell masses and the requested masses sum to at most the available limiting mass. A slow diagonal through successively finer partitions gives the two weak limits; a tightness truncation handles any original points outside bounded regions. In the first subset one may then discard a vanishing fraction so that its maximum distance from x tends to zero, by choosing shrinking radii slowly.

For a given distance value d, the endpoints of its cross edges in the second subset must have radius within the first subset's maximal error of d. The number of such endpoints is little-oh of the original size, uniformly in d: the radial empirical law of the selected second subset converges to the atomless radial restriction, and shrinking intervals for a tight sequence with an atomless weak limit have uniformly vanishing mass. Each such endpoint participates in at most three edges of one distance because four neighbors at that distance would be concyclic. The distance can therefore account for only a vanishing fraction of the original size of cross edges. There are only linearly many distances, yet the two selected subsets generate quadratically many cross edges, a contradiction.

This proves the radial countability assertion. For two atoms, the intersection of their two countable unions of circles is countable, as distinct centers give intersections of size at most two for each pair of radii. For a line support, one atom already suffices by the same argument. For support on a circle of positive radius, an atom lies on that circle, so a circle centered at the atom cannot coincide with the supporting circle. Again their intersection is countable.

## One atom and one diffuse shell

By scaling take the shell radius to be one. Put q equal to one minus p. After discarding a vanishing fraction, split the retained vertices into a core A approaching the center uniformly and a shell S approaching the unit circle uniformly, with respective size fractions p and q. The empirical law on S converges to an atomless law of mass q. Core–core distances approach zero uniformly and core–shell distances approach one uniformly. Shell–shell edges in total have an atomless limiting distance law, since for each first boundary point and specified distance there are at most two second boundary points. In particular their total mass in shrinking neighborhoods of zero, one, or two vanishes.

Away from those three peaks, any color of rank u in the limit has u at most q. Indeed its edges are shell–shell. On fixed chord windows away from zero and two, orient by shorter counterclockwise move, as in the [atomless trim](microscopic-twin-forcing.md#active-colors-have-matchings-after-negligible-total-trimming). Close projected pairs in S are negligible on the quadratic scale, so the total trimming cost over all colors is negligible on that scale. All but a vanishing fraction of colors have at most a uniformly vanishing linear loss, and the resulting injection has size at most the size of S. Any discarded vertices in the initial setup also cost at most three lost edges per vertex per color. Exhaust the windows; two cannot carry positive color-edge mass by the shell–shell distance law. Thus in the joint limit of distance and normalized rank, all edge mass with u greater than q is at zero or one.

Here and below use edge masses divided by the square of the original size, so the rank marginal has density u on the unit interval. The mass above q is
```math
(1-q^2)/2 = p^2/2+pq.
```
This equals exactly the total mass of the two peaks together. Hence all peak mass is in ranks above q. The peak at zero has mass p squared over two, entirely from core–core pairs; the peak at one has mass pq, entirely from cross pairs.

Core–core edges of a single color number at most three halves times the size of A, by summing degrees. Cross edges number at most three times the smaller of the two sizes. Thus the peak at zero can only use ranks up to 3p/2, and the peak at one only ranks up to 3 min(p,q). To justify applying these caps to the full color rank, restrict to a shrinking neighborhood of the relevant peak and a rank above its cap by a fixed margin. Each such color would need a positive linear number of edges of the wrong type. Those edges total little-oh of the square of the size there, so there are only a vanishing fraction of such colors and their edge mass vanishes. Shrinking the margin gives the stated caps. Equivalently this argument can use fixed neighborhoods first and then shrink them in the weak limit.

For p below two thirds, the zero peak capacity gives
```math
p^2\ \le\ \big[(3p/2)^2-q^2\big]_+ .
```
This rearranges to p squared plus eight p minus four nonnegative, or p at least 2 sqrt(5) minus 4. For p at least two thirds the same lower bound is automatic. For q below one third, the peak at one gives
```math
pq \ \le\ \big[(3q)^2-q^2\big]/2=4q^2,
```
so p is at most four fifths. For q at least one third this upper bound is automatic.

These are necessary conditions, not constructions or a complete resolution. A purely atomic limit can still have infinitely many distinct atoms. The mass bound does not yet handle multiple concentric shells, where a single rank class can simultaneously connect several kinds of shell vertices.
