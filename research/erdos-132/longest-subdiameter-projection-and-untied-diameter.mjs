/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM, 2026-12-03
Projection criterion without assuming diameter ties.

Problem: every set of n>=5 distinct planar sites should have a
positive subdiameter length of multiplicity at most n.
Erdős–Fishburn Conjecture 4:
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
Clemen–Dumitrescu–Liu: https://arxiv.org/abs/2505.04283
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. Choose any orthonormal horizontal/vertical axes. Let
delta be the largest absolute horizontal projection among all
positive subdiameter pairs. Suppose some pair attaining delta has
length ell whose every realization has absolute horizontal
projection delta. Then the number of pairs at ell is at most n.
Thus in any counterexample, for EVERY direction and every length
of a subdiameter pair that maximizes projected separation, that
same length is realized by a pair with strictly smaller
projected separation. In particular the affine metric rigidity
of commit 6678391 does not require preserving diameter ties:
if a quadratic form respects ties at all subdiameter lengths,
it is a scalar multiple of the Euclidean metric on any
counterexample. This remains a necessary condition only.

Proof of the projection criterion. There are subdiameter pairs,
as at most three planar sites can be mutually equidistant.
If delta=0 then all ell edges join sites within one column,
at a fixed nonzero vertical separation. These form disjoint
paths and are already rare. Assume delta>0 and write b>=0
for the absolute vertical gap of ell edges.

Join two occupied x-columns whenever their separation is delta.
The finite column graph consists of paths of consecutive
delta-spaced columns, including isolated columns. In each
component of r columns index them by 0,...,r-1. All pairs of
points in nonconsecutive columns of this path realize the
diameter D: their horizontal separation is >delta. Every ell
edge in the path joins consecutive columns. At a fixed gap b
the ell graph between two adjacent columns is a forest:
for b>0 a lowest vertex on a supposed cycle can have only one
neighbor above in the opposite column; for b=0 it is a matching.
Thus for column sizes c_i,c_(i+1) the edge count is at most
c_i+c_(i+1)-1, and also at most 2*min(c_i,c_(i+1)).

Whenever every pair between two columns has length D, the
vertical gap is a constant. The two column sizes sum to at
most three: for a fixed height, at most two heights are at
the gap; if there are two different heights in one column,
their two candidate-height sets have intersection of size at
most one. When a column is doubled, the opposite singleton's
height is the midpoint of its two heights, and the gap is
positive.

For r<=2 the result follows from the forest bound. For r=3
the end columns have sizes summing to at most three. If the
sum is two, each edge count is at most min(2,c_middle);
this gives at most the total vertices. If the sum is three,
c_middle=1 gives at most three edges; c_middle=2 gives at most
2+3 by the forest bound for the doubled end; c_middle>=3
gives at most 2+4=6. In each case the edge count does not
exceed the number of vertices of this component.

For r>=4 every column has a nonconsecutive partner, so each
c_i<=2. Doubled columns must be pairwise adjacent, thus there
are at most two. Summing c_i+c_(i+1)-1 bounds the total by
  (sum_i c_i) - 1 + (number of doubled interior columns).
Only two adjacent doubled interior columns can be a problem;
then it suffices to shave one from a two-column forest bound.

If r>=5, some column is nonconsecutive to BOTH doubled
columns: the union of the excluded windows is at most four
columns. Its height is the common midpoint of the two doubled
height sets. Reflection in this height gives a fixed-point-free
involution on the ell edges BETWEEN the doubles (neither
column has a point at the midpoint), so there are an even
number of such edges. The forest bound three improves to two.

If r=4, only columns 1 and 2 are doubled. Let the exterior
singleton heights be y0,y3. Set h=sqrt(D^2-4*delta^2)>0.
The double in column 1 has heights y3+-h, and the double in
column 2 has heights y0+-h, by their D pairs to columns 3
and 0 respectively. If the ell graph between columns 0 and 1
fails to reach its bound two, we already saved an edge. If
it reaches two, then b=h and y0=y3 (the only point equidistant
in height from y3+-h). Between columns 1 and 2 the absolute
height differences are then 0 or 2h, so no central edge has
gap b=h. In every case the component edge count is <= its
vertex count. Sum over components to prove the theorem.

Metric rigidity. A nonscalar real symmetric H has distinct
eigenvalues in orthonormal axes. If v^T H v respects all
subdiameter ties, then ell^2 and v^T H v jointly determine
the squared horizontal projection for every subdiameter
class. Take any class maximizing the horizontal gap and use
the theorem; D may split under the affine change. Equivalently
the trace-zero rank of the vectors v*v^T-w*w^T must be two
for subdiameter ties alone. All arithmetic/field conclusions
of 6678391 still follow; no claim of full geometric rigidity
under non-affine or nonlinear motions.

Verification below: exact squared distances on integer grids,
also after multiplying y^2 by three or five. For eligible
labels the total is checked against n. Separate four-column
configurations exercise the only branch where rooted diameter
midpoints need not initially agree. Literature routes checked:
original source, live entry and discussion route, convex
results, and projection/affine searches. No reservation or
publication.
*/
import assert from "node:assert/strict";

let tests=0, eligible=0, positive=0, mixed=0;
function verify(P,f){
  const edges=[];
  let D=0;
  for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
    const dx=Math.abs(P[i][0]-P[j][0]),dy=P[i][1]-P[j][1];
    const d=dx*dx+f*dy*dy;
    D=Math.max(D,d);edges.push([d,dx]);
  }
  let max=-1;
  const by=new Map();
  for(const [d,dx] of edges)if(d<D){
    max=Math.max(max,dx);
    if(!by.has(d))by.set(d,[]);
    by.get(d).push(dx);
  }
  assert(max>=0);
  for(const v of by.values())if(v.includes(max)){
    if(v.some(x=>x!==max)){mixed++;continue;}
    eligible++;if(max>0)positive++;
    assert(v.length<=P.length);
  }
  tests++;
}
for(const [w,h] of [[3,4],[4,3],[2,6],[1,8]]){
  const grid=Array.from({length:w*h},(_,i)=>[i%w,Math.floor(i/w)]);
  for(let mask=1;mask<1<<grid.length;mask++){
    const p=grid.filter((_,i)=>mask>>i&1);
    if(p.length>=5)for(const f of [1,3,5])verify(p,f);
  }
}
let four=0;
for(let a=0;a<=40;a++)for(let h=1;h<=40;h++)for(let d=1;d<=40;d++){
  // The nonconsecutive column pairs all have the same D iff
  // a^2+9d^2 == h^2+4d^2 for this prescribed height pattern.
  if(a*a+9*d*d!==h*h+4*d*d)continue;
  const P=[[0,0],[d,a-h],[d,a+h],[2*d,-h],[2*d,h],[3*d,a]];
  verify(P,1);four++;
}
for(let d=1;d<=40;d++){
  // Handles y0=y3, h=sqrt(5)*d exactly without floating point.
  const P=[[0,0],[d,-d],[d,d],[2*d,-d],[2*d,d],[3*d,0]];
  verify(P,5);four++;
}
console.log({tests,eligible,positive,mixed,four});
