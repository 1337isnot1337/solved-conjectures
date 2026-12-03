// Erdős #132 | Erdős dot 2 | Partial: two disjoint diametral pairs.
// For even n, this rules out counterexamples in the top part of
// the runner-up multiplicity range; the low-excess range remains.
// Exact target: https://www.erdosproblems.com/132
// Erdős–Fishburn, Conjecture 4: https://doi.org/10.1016/0166-218X(94)00046-G
// Previous disk-arc counting: commit 418041d.
// Previous convex-nonendpoint criterion: commit 475c23d.
//
// Let L be the runner-up and D the diameter. Suppose exactly two
// disjoint pairs aa' and bb' realize D. Let z be the number of
// points outside these four endpoints with no L-mate in X.
// For every choice of one endpoint a of the first pair and one
// endpoint b of the second (rename their partners accordingly),
// set E(x,y)=1 if their distance is L and 0 otherwise. Then
//
//    m(L) <= n-z+2+E(a,b)+E(a,b')*E(b,a').
//
// In particular optimize the right side over the four covers.
// If B denotes the minimum of the last three terms with the
// constant 2 included, B<=4. If any of the four cross pairs of
// endpoints is shorter than L, B<=3; if there are two adjacent
// short cross pairs, B=2. 'Adjacent' means sharing an endpoint.
//
// Proof. Delete the z L-isolates, which changes neither L nor D.
// Take S={a,b}, H=remaining vertices off S; H has all distances
// <=L. For p in S, its L-neighbors in H lie on an arc of angle
// at most pi/3, as in the cited arc lemma. Except for the two
// extreme neighbors, they are L-isolated within H. Let U be the
// union of both sets of middle neighbors. The L-graph in H has
// at most |H|-|U| edges by the planar diameter bound. The
// S-to-H edges have at most four extreme incidences and exactly
// |U| + (number of common middle points) middle incidences.
//
// The centers a,b have distance <=L. The two intersections of
// their radius-L circles, if both present in the plane, are
// separated by sqrt(4L^2-|a-b|^2)>=sqrt(3)L, and so at most one
// belongs to H. This improves ordinary two-circle intersection
// counting for a diameter-free H.
//
// In fact, if x is middle for BOTH a and b, one extreme on a's
// arc must be b'. To see this, use the geometric isolation lemma
// with center a and put b in the role of candidate L-neighbor
// of x. If b is within L of both extreme points, the lemma
// rules out |b-x|=L (and b is distinct from a). Its only point
// of distance above L is b', so b' must be one of those extremes:
// E(a,b')=1. Swapping the roles gives E(b,a')=1. Therefore the
// duplicate middle count is bounded by E(a,b')E(b,a'). Adding
// the internal pair in S gives the formula. For the optimum
// statements choose a short cross pair as S, and if two share
// an endpoint, choose one so the other kills the duplicate term.
//
// Application to even n. If m(L)<=n, L itself works. Otherwise
// if m(L)>=n+B, the formula forces z=0 (and m(L)=n+B). In that
// case every one of the n-4 nonendpoints is strictly exposed
// after removing the four endpoints: the radius-L disk centered
// at a mate contains the residual set and its tangent exposes
// the point. For n even, n>=12, the maximal non-D label budget
// in a counterexample with two diameters is b=n/2-2, and
// n-4=2b. Thus the convex nonendpoint criterion of commit
// 475c23d gives a contradiction. Orders through ten follow
// from the cited small-order inputs of 475c23d. More generally
// for even n any z=0 configuration is settled by the same
// argument, irrespective of L multiplicity. Remaining even
// candidates must have 1<=z<=B-1 and n+1<=m(L)<=n+B-1;
// odd n still falls one vertex short even when z=0.
//
// The geometric arc argument also sharpens the older generic
// cover bound when S is independent in the DIAMETER graph:
// for |S|=s, any two centers have separation <=L, so any two
// have at most one common L-neighbor within H, not two.
// The earlier arc count then gives m(L)<=n+s(s+1)/2+e_L(S).
//
// Exact finite regression: optimize the four cover expressions
// for all 16 Boolean cross-edge patterns, with bit r,c giving
// the L indicator between endpoint r and endpoint c.
import assert from "node:assert/strict";
const hist=[0,0,0,0,0];
for(let mask=0;mask<16;++mask){
  const E=(i,j)=>(mask>>(2*i+j))&1;
  let B=4;
  for(let i=0;i<2;++i)for(let j=0;j<2;++j)
    B=Math.min(B,2+E(i,j)+E(i,1-j)*E(1-i,j));
  assert(B<=3 || mask===15);
  for(let i=0;i<2;++i)for(let j=0;j<2;++j)
    if(!E(i,j)&&(!E(i,1-j)||!E(1-i,j)))assert(B===2);
  ++hist[B];
}
assert(hist[2]===9 && hist[3]===6 && hist[4]===1);
console.log({patterns:16,hist});
