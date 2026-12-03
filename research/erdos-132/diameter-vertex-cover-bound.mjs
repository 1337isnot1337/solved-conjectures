// Erdős #132 | Erdős dot 2 | Partial: a diameter-vertex-cover bound.
// No polynomial motion hypothesis. This bounds the second label only.
//
// Let L<D be the two largest distances of n planar points, and let S
// be a vertex cover of the diameter graph of size s, with H the
// remaining set. If e_S is the number of L-pairs in S, then
//
//          m(L) <= n + s^2 + e_S.
//
// In particular a diameter star (including a unique diameter) gives
// m(L)<=n+1. This bound is attained for every n>=4, even with just
// one diameter, so the second-largest label alone cannot settle
// that case of the Erdős–Pach conjecture.
//
// Arc lemma. For p in S, the L-neighbors of p in H lie in an arc of
// angular width <=pi/3 on its radius-L circle. Indeed all H-pairs
// have length <=L, so the minor angular separations are <=pi/3.
// Unwrap angles relative to a fixed neighbor in [-pi/3,pi/3];
// their total range is <=2*pi/3<pi, hence is in fact <=pi/3.
// Every neighbor b strictly between the extremal neighbors a,c
// along the arc is isolated in the L-graph of H.
//
// Proof of isolation. Translate p to zero, rescale L to one, and
// rotate b to 1. If q in H had |q-b|=1, then |q-a|,|q-c|<=1.
// Comparing squared distances and using |a|=|b|=|c|=1 gives
// Re(q*conj(a-b))>=0 and Re(q*conj(c-b))>=0. The imaginary
// parts of a-b,c-b have opposite signs and their real parts are
// strictly negative. A positive combination eliminating their
// imaginary parts gives Re(q)<=0. But the circle |q-1|=1 has
// Re(q)>=0, with equality only at q=0=p, not in H. Contradiction.
//
// Counting. Let U be the union of all these middle-neighbor sets
// over p in S. They are isolates in the L-graph of H. By
// Hopf–Pannwitz, m_L(H)<=|H|-|U| because all surviving L-edges
// are diameter edges in H minus U (the empty edge case is trivial).
// The S-to-H edges have at most 2s extremal reports; all others are
// middle-neighbor incidences. If a point x in U is a middle neighbor
// of r_x centers, its duplicate count r_x-1 is at most C(r_x,2).
// Any two fixed centers have at most two common L-neighbors, so
// sum_x(r_x-1)<=2*C(s,2). Therefore
// m(L)<= (n-s-|U|) + 2s + |U| + 2*C(s,2) + e_S,
// giving the stated bound.
//
// Star equality obstruction. For s=1, an excess requires at least
// two L-neighbors of the diameter center, and the L-graph after
// removing that center and the middle neighbors must have an odd
// cycle. If not, that graph is a straight-line diameter thrackle
// with no cycle (all its cycles would be odd), hence has at most
// one fewer edge than vertices unless there are no vertices. In
// the relevant case it contains the two extremal neighbors. If the
// diameter is unique, say pq, such an odd cycle on the p-deleted
// side must hit q: on the common L-lens of p,q the L-graph is
// bipartite, by the preceding odd-cycle shield checkpoint.
// In the unique-diameter equality case, discard the middle neighbors
// of BOTH p and q. These are disjoint sets of L-leaves, so discarding
// them preserves m(L)-n. Each endpoint now has L-degree at most two.
// The graph off p,q is a forest: by the shield it is bipartite, and
// its L-edges are diameter edges. Equality m(L)=n+1 then forces this
// forest to be a connected tree and both endpoints to have degree two:
// a forest on n'-2 vertices has at most n'-3 edges, while the two
// endpoints contribute at most four, in the remaining n'-vertex set.
//
// Sharpness for the second label. Start with the two equilateral
// triangles glued along an edge: a=(-1/2,0), b=(1/2,0),
// p=(0,sqrt(3)/2), q=(0,-sqrt(3)/2). Their unique diameter is
// |p-q|=sqrt(3) and their other five pairs have length 1.
// At the unit-circle point p+(0,-1), distances to a,b,q are all
// strictly below 1. Choose any additional n-4 distinct points of
// that circle in a sufficiently small arc around that point.
// By continuity they all remain at distance <1 from a,b,q and
// from one another, and at unit distance from p. Thus D is still
// unique and 1 occurs 5+(n-4)=n+1 times. Other distances are not
// constrained to be rich, and this is not a conjecture counterexample.
//
// Related primary work: Vesztergombi's outer/inner leaf property
// (Proposition 4) and general two-largest inequalities.
// https://doi.org/10.1016/0012-365X(87)90027-6
// https://doi.org/10.1016/0012-365X(95)90202-8
// https://www.erdosproblems.com/132
// https://github.com/1337isnot1337/solved-conjectures/commit/5efa8d32c6452cbed402ae6c8f505dbeef38d72c
//
// Exact rational regression for the arc lemma. All points use one
// common integer denominator. It is not a scan for #132 instances.
import assert from "node:assert/strict";
const pp=Array.from({length:41},(_,i)=>BigInt(i-20));
const Q=20n;
const den=pp.reduce((x,t)=>x*(Q*Q+t*t),1n);
const U=pp.map(t=>{
 const d=den/(Q*Q+t*t);
 return [(Q*Q-t*t)*d,2n*Q*t*d];
});
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b];
const ds=([a,b],[c,d])=>(a-c)**2n+(b-d)**2n;
let cases=0, feasible=0;
for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++)
for(let k=j+1;k<U.length;k++){
 const a=U[i],b=U[j],c=U[k];
 if(ds(a,c)>den*den)continue;
 for(const u of [...U,...U.map(neg)]){
  const q=add(b,u);++cases;
  if(ds(q,a)<=den*den && ds(q,c)<=den*den){
   assert(ds(q,[0n,0n])===0n);++feasible;
  }
 }
}
console.log({cases,feasible});
