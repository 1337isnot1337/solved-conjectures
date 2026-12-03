// Erdős #132 | Erdős dot 2 | Partial: charge the arc-leaf pairs.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Builds on 9767f97 and the unique-diameter arc work 6ad74d2.
// Related runner-up literature: https://doi.org/10.1016/0012-365x(87)90027-6
//
// Let D>L>r1>r2>... be the distinct labels, F the D-endpoints.
// For p in F consider the radius-L arc of its L-mates outside F.
// Its two extreme points are marks; interior points are leaves
// with only one L-mate globally, namely p (9767f97). Different
// arcs have disjoint leaves, but may share marks.
//
// For a fixed label r_k and two DISTINCT arcs, each leaf-leaf pair
// can be charged to a corner (one mark on each arc) of length
// strictly greater than r_k. A corner of length L can receive at
// most k-1 pairs; one of length r_i can receive at most
// max(k-i-1,0) pairs. In particular no leaf-leaf pair has length
// r1. Each r2 leaf-leaf pair injects into an L-corner. Within one
// arc there is at most one r2 leaf-leaf pair, requiring the two
// marks at distance L. The bound is across arc instances: a
// geometric corner shared by several arcs is not a single slot.
//
// Proof of strict convexity used in charging: take any point x
// other than an arc's center p. Squared distance to an angular
// parameter t on the arc is
//   f_x(t)=L^2+|x-p|^2-2L Re((x-p)*exp(-it)),
// using complex-plane coordinates. At each endpoint, |x-mark|<=L
// since the mark is not in F (also true for x equal to the mark),
// so the radial dot product is >=|x-p|^2/(2L)>0. Intermediate
// radial directions are positive combinations of the endpoint
// directions since the width is <=pi/3. Thus f_x''(t)>0 all
// along the arc. In particular, an interior level hit can be
// charged to the left mark if the derivative there at the hit
// is <=0, otherwise to the right mark. Its assigned mark value
// is strictly bigger, and each mark receives at most one hit of
// each fixed value for this x (the derivative is strictly
// increasing and the function monotone on each branch).
// No hit of a sub-L label is possible when x is the center.
//
// Apply this first to x-leaf on arc A with y fixed on arc B.
// Charge its r_k hit to a mark a. The new distance |a-y| is
// strictly larger, and below L: y's only L-mate is its center
// in F, whereas a is outside F. It is thus some r_j, j<k.
// Apply the same charge to y on B with a fixed to obtain a mark
// c and |a-c|>r_j>r_k. Given the corner (a,c) and rank j, the
// second charge has at most one y, and the first has at most
// one x for that y. Counting allowed intermediate ranks proves
// the stated capacities. For the same arc apply the argument
// to ordered pairs. The only possible ordered L-corners are
// the two orientations of its pair of marks, so at r2 there
// are at most two ordered pairs, hence one unordered pair.
//
// Also, for any fixed nonleaf x and any arc, the number of r_k
// pairs from x to its leaves is bounded by the number of its
// two marks at distance >r_k from x (zero if x is its center).
// So for r1/r2 the total missing leaf incidences can be charged
// to a weighted graph on the marks and the nonleaf vertices.
// Remaining gap: several arcs can use the same marks, and
// r-pairs among nonleaves outside the exposed core are not
// included here. No full-conjecture claim.
//
// Exact regression for the two successive charges on integer
// separately strictly convex grids. This tests the branch
// counting, not geometric realization by circular arcs.
import assert from "node:assert/strict";
let grids=0,pairs=0;
for(let m=3;m<=7;++m)for(let n=3;n<=7;++n)
for(let a=-3;a<=8;++a)for(let b=-3;b<=8;++b)
for(let z=-2;z<=2;++z){
  const f=(i,j)=>(i-a)**2+(j-b)**2+z*i*j;
  const ranks=[...new Set(Array.from({length:m*n},(_,q)=>f(Math.floor(q/n),q%n)))].sort((u,v)=>v-u);
  const slots=new Set();
  for(let i=1;i<m-1;++i)for(let j=1;j<n-1;++j){
    const ii=2*(i-a)+z*j<=0?0:m-1;
    const jj=2*(j-b)+z*ii<=0?0:n-1;
    const d=f(i,j),mid=f(ii,j),top=f(ii,jj);
    assert(d<mid&&mid<top&&mid<ranks[0]);
    const slot=[ii,jj,d,mid].join(":");
    assert(!slots.has(slot));slots.add(slot);++pairs;
  }
  ++grids;
}
console.log({grids,pairs});
