import assert from "node:assert/strict";
/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Wide-gap result: 6541563094fa1e5fd16072e0d773b8adfbd0fdaa.
Earlier disconnected analysis: f5856abfc7af6cefb9fb0ef761368dcbfb8a642e.
Small-order dependency: Section 4.4 of
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension.

Theorem. Let D>L>r be the top three distances, L>sqrt(2)r, and let
the short graph (distance <=r) be disconnected, induced-P4-free,
and have independence number at most three. Then the desired
nondiameter distance exists in all of the following cases:
  * all short components are complete, or the clique component
    external to a noncomplete component has at least two vertices;
  * the noncomplete component has Euclidean diameter >sqrt(3)r;
  * D<=2r and the r-graph on the universal vertices of that
    component has at most one component containing an edge.
The last condition may hold even when the component diameter
is <=sqrt(3)r. The theorem is a restricted extension into the
smaller-gap range, not the full Erdős–Pach conjecture.

Proof. Scale r=1. The short graph has no induced C4. For four
points in cyclic index order, the sum of squared lengths
of the two diagonals is at most the sum of the four squared
sides (the difference is the square of the sum of one opposite
pair of vectors minus the other). In an induced C4 the sides
would give at most 4, but both diagonals are long (>sqrt(2)),
giving more than 4.

A connected P4,C4-free graph has a universal vertex: for any
adjacent x,y, their closed neighborhoods are nested, since
two exclusive witnesses would form an induced P4 or C4.
A vertex with maximum closed neighborhood size thus contains
all neighbors' neighborhoods and is universal in its
component. If all components are complete, sum the diameter
bound. Otherwise additivity of independence numbers gives one
noncomplete component C of independence two and one clique
component E. Removing all universal points W from C leaves a
disconnected graph, since a universal point in a connected
remainder would have been universal in C. This remainder has
exactly two components U,V, both complete by independence two.
The union of W with either side is complete.

For |E|>=2 the short-connected-subset bound in f5856ab extends:
all common long points of a pair at separation s<=1 belong
to the equal-radius vertical locations or the mixed columns
x=+/-m at heights +/-b. Equal-radius heights have magnitude
>=sqrt(L^2-1/4)>1. If b>1/2 there are at most four per
short-connected component; if b<=1/2, the equation
(m-s/2)^2+b^2=L^2 implies m>1, and at most two occur per
component. The no-mixed-intersection case is immediate.
Apply to a short pair of E for C and vice versa using any
short edge of C. Then n<=8, covered by the cited small-order
theorem. So assume E is the isolated point a.

Fix p in U and q in V. Their distance h is long and at most 2
since they share the universal points. Define coordinates with
p=(0,0),q=(h,0). Every u in U has x< h-1: its disk bound
and long distance to q give x <=(h^2+1-L^2)/(2h)< h-1 by
L^2>2 and (h-1)^2>=0. Similarly V is to the right of x=1.
The points W are in the overlap of these unit disks and hence
between the two sides. As in f5856ab, at most two W points
can have r-mates in both U and V: such a point is a singleton
horizontal section of the intersection of all unit disks
centered in U union V. Three such sections contradict strict
convexity by taking a segment between the extreme two points.

If the component has Euclidean diameter >sqrt(3), choose the
p,q pair at that diameter (every excessive distance is between
U and V). The overlap lens then gives diam(W)<1. For D>2
all U-V distances are L, because diam(C)<=2 via W. One side
is a singleton because a two-by-two full cross L block would
give two equal-circle intersections more than one apart inside
a clique. The contribution on the singleton side saves one
from the crude diameter bounds, exactly as f5856ab, so m(r)<=n.

For D<=2 the annular forest lemma of 6541563 applies to U union W
and V union W even at L>sqrt(2): the projection strip for each
short clique about a has width at most 2-sqrt(L^2-1/4)
<2-sqrt(7)/2<sqrt(3)/2. The proof uses only that this narrow
strip and vertical range <=1 force all unit edges across a
horizontal midline, and then the monotone circle-envelope
argument proves acyclicity. Both cliques have radii L or D
about a because a is short-isolated.

Let H be the common r-forest induced on W, including isolated
vertices as one-point components. Contract each component
in the two larger r-forests. Contraction preserves a forest;
two parallel attachments from one side vertex to the same
component would already have made a cycle. Delete uncontacted
W-components from each contracted graph. If b denotes the
number of W-components that touch both U and V, the two forest
bounds, followed by adding the internal H edges back once, give
   m(r) <= |U|+|V|+k+b-2 + |W|-k = |C|+b-2,
where k is the total number of components of H (uncontacted
ones can only decrease the RHS). Both contracted graphs
are nonempty because U,V are. A bridging singleton is a
double-active W point, of which there are at most two.
If H has at most one nontrivial component, b<=3 and
m(r)<=|C|+1=n. If diam(W)<1, there is no nontrivial component
and the stronger m(r)<=n-1 follows. This finishes the stated
cases. The multiple-nontrivial-component and other structural
cases at smaller gaps remain open.
*/

// Exact arithmetic replay: 2 - sqrt(7)/2 < sqrt(3)/2 is
// equivalent to sqrt(21)>3 after squaring sqrt(7)+sqrt(3)>4.
assert(21>9);
let checked=0;
for(let k=0;k<=10;k++)for(let nW=k;nW<=24;nW++)
  for(let nU=1;nU<=8;nU++)for(let nV=1;nV<=8;nV++)
    for(let b=0;b<=Math.min(k,3);b++){
      const restored=nU+nV+k+b-2+nW-k;
      assert(restored<=nU+nV+nW+1);
      checked++;
    }
console.log({accountingCases:checked});
