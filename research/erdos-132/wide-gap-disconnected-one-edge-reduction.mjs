import assert from "node:assert/strict";
/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Previous case: 7dcad238cd7cd7ad3faa6ca85487e0e90ffdd02b.
Same source for small orders:
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
Section 4.4.

Theorem. Assume D>L>r with L>sqrt(3)r. After the previous
wide-gap reductions (four or more mutual long points, two anchors,
and connected/induced-P4 cases), any possible counterexample
consists of one noncomplete, P4-free proper interval component C
of short distances and a single isolated vertex, with D<=2r.
For that residual shape, m(r)<=n+1. Moreover equality requires
two shared active vertices and simultaneous tight diameter bounds
on the two cliques described below. Thus the only remaining
third-distance obstruction in the wide-gap family is one edge.
No claim for smaller gaps or full resolution.

Scale r=1. We need handle only a disconnected P4-free proper
interval graph of independence number three: see 7dcad23 and
its prerequisites. Independence numbers add over components.
If all components are short cliques, the planar diameter bound
in each gives m(r)<=n directly. Otherwise the only possible
component repartition is one noncomplete C of independence
number two and one clique E.

If E has >=2 vertices, both components have <=4 vertices.
Here is the circle-geometry reason, strengthening the common-
long-neighbor argument of bb06e19. For a short pair s apart
(0<s<=1), put its members at (+/-s/2,0). Common long neighbors
lie on the vertical axis at heights +/-sqrt(R^2-s^2/4),
R in {L,D}, or in two mixed columns at x=+/-m with heights
+/-b, where m=(D^2-L^2)/(2s). The axis heights exceed 1 in
magnitude. If b>1/2, no short edge joins the two half-planes
and there are <=4 candidates in each. If b<=1/2,
(m-s/2)^2+b^2=L^2 implies m>1, so both mixed columns and the
axis are mutually short-disconnected; each column or axis
half has at most two candidates. If mixed points do not
exist, the axis halves alone suffice. Every short-connected
subset of the common long neighborhood therefore has <=4
points. Apply this first to a chosen close pair in E and then
to any short edge in connected C. Hence n<=8 and the known
small-order theorem applies.

It remains to consider a singleton E. Take the first and
last vertices p,q in an umbrella ordering of C. They are
nonadjacent because C is not complete, hence h=|pq|>=L
and h<=2 since the endpoints have a common short neighbor
(C is connected and P4-free). Every vertex touches p or q:
otherwise that vertex with p,q would be an independent triple.
Partition C into U (short only to p), V (short only to q),
and W (short to both). Every W vertex is universal in C by
the umbrella property, and U and V are short cliques by
independence number two. No U-V short edge exists, as it
would give the induced P4 p,u,v,q. Also W has diameter <1 by
the midpoint bound for a pair lens with h>sqrt(3).

There are at most two vertices of W with r-neighbors on both
sides. Indeed set p=(0,0),q=(h,0). Every u in U has
u_1 <= (h^2+1-L^2)/(2h) < h-1, while all W points have
first coordinate in [h-1,1], and every v in V has v_1>1 by
reflection. The strict inequality follows from L^2>3 and
h^2-2h+2>0. Let K be the intersection of all closed unit
disks centered at U union V. A vertex w in W has its entire
horizontal slice of K reduced to just w if it has r-mates
on both sides: the U mate prevents motion to its right and
the V mate prevents motion to its left. Since K is an
intersection of finitely many strictly convex disks, the
open segment between any two distinct points of K is in
its interior. There cannot be three such singleton slices:
the middle height would then contain a point of the open
segment between the low and high points, hence interior.
The three heights would be distinct because their slices
are singletons.

Let W_U and W_V be the vertices of W with an r-mate in U
and V respectively. All r-edges are counted exactly once
in the two diametrical graphs on U union W_U and V union W_V,
since W-W has none and there are no short intercomponent edges.
The diameter bounds give
   m(r)<=|U|+|V|+|W_U|+|W_V|<=|C|+2=n+1.
If either side contains just one vertex, its diameter graph
is a star (possibly empty), saving at least one, and so
m(r)<=n. If D>2, all lengths in C are <=2 by the universal
neighbor; thus every U-V distance is exactly L. If both
sides have two vertices this yields a forbidden K2,2 of
L-edges inside their cliques: the two intersections of
equal radius-L circles centered at a U pair (separation <=1)
are more than 1 apart, but would be the two V points.
Thus one side is a singleton and D>2 is settled.

The remaining equality m(r)=n+1 requires both sides to have
at least two vertices, exactly two double-active points,
no inactive W vertices, and saturation of both diameter
edge bounds. This reduction does not assert such a shape
is realizable.
*/

// Simple exact incidence regression for the two-double-active bound:
// the symmetric lens on centers three units apart with radius two
// has its two simultaneous contacts at (3/2,+/-sqrt(7)/2).
// Work in doubled coordinates. Verify the midpoint interior and
// that on either contact's horizontal line, the disk inequalities
// together force x=3 (the two boundary directions oppose).
const Y2=7, R2=16;
assert(3*3+Y2===R2);
assert(3*3<R2);
for(let x=-20;x<=20;x++){
  if(x*x+Y2<=R2&&(x-6)**2+Y2<=R2)assert(x===3);
}
console.log({twoLensSlicesChecked:true});
