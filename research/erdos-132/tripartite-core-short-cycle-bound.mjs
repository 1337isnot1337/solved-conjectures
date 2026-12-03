// Erdős dot 2: Erdős #132, tripartite core; partial, not a full resolution.
// Source: https://www.erdosproblems.com/132 (Erdős–Fishburn, Conjecture 4,
// https://doi.org/10.1016/0166-218X(94)00046-G).
//
// Let D>L>r be the three largest distances. Suppose deleting w points
// that have no incident L-edges leaves c points split into at most three
// classes, with same-class distances <=r and different-class distances
// in {L,D}. Normalize L=1. If r<(sqrt(7)-1)/2, then
//     m(L) <= max(c, floor((7*c-12)/4)).
// In particular this verifies #132 for these sets when w is at least the
// excess of this bound over c. No general core decomposition is asserted.
//
// 1. The L-graph is plane. If segments ab and cd cross properly, some
// pair of endpoints share a class. Rename such a pair a,c. Then ad,cb
// are both cross-class, but at the intersection o the broken paths
// a-o-d and c-o-b have total length 2, so |ad|+|cb|<2. Impossible.
// No segment interior can contain a third point (that point would be
// short to both ends); equal lengths prevent overlap at a shared end.
//
// 2. L-triangles are vertex-disjoint. At a shared vertex both triangles
// use the other two classes. Two neighbors in the same class differ by
// an angle delta<60 degrees on its L-circle. Write the bearings of the
// first triangle as 0 and +60. The second same-class bearing is delta
// in (-60,60), and its opposite-class bearing must be delta+60: the
// alternative delta-60 is over 60 degrees from +60 in circular angle.
// For delta nonzero one crossed pair then has angle 60-|delta|<60,
// contradicting the cross-class minimum. Delta=0 gives the same triangle.
// An L-triangle is empty: an interior point would be short to all three
// vertices by convexity and would have to belong to three classes.
//
// 3. A 4-cycle is a rhombus; one opposite pair has the same class
// by the pigeonhole principle, hence short diagonal s<=r. The other
// diagonal has length sqrt(4-s^2)>1+r, by the assumed threshold, and is
// therefore D between different classes. Every extra vertex in the
// class of the short diagonal would be at distance <=1+r from both
// opposite vertices, so both distances must be 1. The only two circle
// intersections are already used. Every extra point in either of the
// other two classes is similarly at distance 1 from both short-diagonal
// vertices, again impossible. Thus the entire core is this rhombus,
// with m(L)=4. A two-class coloring would already be impossible.
//
// 4. No 5-cycle. Its class sequence, after rotation/relabeling, is
// A B A B C (vertices 0 through 4). Chords 03,14,24 cannot be L since
// each would give a 4-cycle in a core of size >=5, so all three are D.
// Put 0,3 at (-D/2,0),(D/2,0); vertex 4=(0,h), h=sqrt(1-D^2/4),
// reflecting if necessary. Since 1 is at distances 1 from 0 and D
// from 4, its two possible positions are (-D,h) and
// (D-D^3/2,h*(1-D^2)). The first is farther than D from 3, so only
// the latter remains; for h=0 the candidates coincide and fail too.
// Vertex 2 is the reflection of 1. Thus |2D-D^3|=1. For 1<D<=sqrt(2)
// the expression D*(2-D^2) decreases from 1 to 0, so D^3-2D=1.
// Factoring by D+1 gives D=phi=(1+sqrt(5))/2. Then 1 has x=-1/2
// and 2 has x=1/2, so even the horizontal separation of 0 and 2
// exceeds 1. Those vertices have the same class, contradiction.
//
// 5. In a connected component on v vertices with a cycle of length
// >=6, the outer facial walk has length >=6. Otherwise its boundary
// (length <=5) consists of a triangle and possibly a backtracked
// bridge, and all other nonbridge edges would be inside that empty
// triangle. Each bounded face is triangular or has length >=6 (a
// length-5 walk can only be a triangle with a backtracked bridge, and
// no edge lies inside its empty triangle). With t<=floor(v/3)
// triangular faces, Euler gives 2e>=6(e-v+2)-3t, so
// e<=floor((6*v-12+3*t)/4)<=floor((7*v-12)/4).
// If all cycles are triangles, vertex-disjointness gives e<=v-1+t
// (delete one edge per triangle). For v<=4 this is <=v, and for v>=5
// it is <=floor((7*v-12)/4), since v-1+v/3 <= (7*v-12)/4 for v>=5.
// Summing e<=v for small/low-density components and
// 4e<=7v-12 for the others gives the stated global max bound.
//
// Below: numerical identity checks only. The arguments above prove the
// real inequalities, not the finite checks.
import assert from "node:assert/strict";
const phi=(1+Math.sqrt(5))/2;
const tau=(Math.sqrt(7)-1)/2;
const d=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
let checks=0;
for(let k=1;k<1000;k++){
 const R=1+k/1000, h=Math.sqrt(1-R*R/4);
 for(const p of [[-R,h],[R-R**3/2,h*(1-R*R)]]){
  assert(Math.abs(d(p,[-R/2,0])-1)<1e-12);
  assert(Math.abs(d(p,[0,h])-R)<1e-12);
  checks+=2;
 }
 const r=tau*k/1000;
 assert(Math.sqrt(4-r*r)>1+r);
 checks++;
}
assert(Math.abs(phi**3-2*phi-1)<1e-12);
assert((phi+1)/2>1);
for(let n=5;n<=10000;n++){
 assert(n-1+Math.floor(n/3)<=Math.floor((7*n-12)/4));
 checks++;
}
console.log(checks+2+" identity and counting checks passed.");
