// Erdős #132 | Erdős dot 2 | Partial theorem beyond unique diameter.
// Every set with exactly TWO diametral pairs sharing a vertex
// satisfies the conjecture. For EVEN n this also holds for a
// diameter graph consisting of a three-edge star and isolates.
// General sufficient condition below does not require a star.
//
// Statement/source: Erdős–Fishburn (1995), Conjecture 4, p.146:
// https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Altman/Fishburn convex classifications: cited in §2.1 of
// https://arxiv.org/html/2505.04283v5#S2.SS1
// Small orders through ten: specialist §4.4 at
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
// The specialist §5.3 considers two points INSIDE a cocircular
// hull when the diameter is a hull chord. Here the circle omits
// every diameter endpoint, and at least one diameter is entirely
// outside its selected core. The range argument was previously
// developed for exactly one diametral pair in commit 0cc7f90.
//
// Let d be the number of pairs at the diameter D, L be the second
// distance, and b=floor((C(n,2)-d)/(n+1)). If X is a counterexample
// there are at most b non-diameter labels. The following suffices
// for b>=4: there is a strictly convex subset of at least 2b
// points disjoint from ALL endpoints of diameter pairs.
//
// Proof of the sufficient condition. Keep any 2b points of the
// convex subset, calling this set Y. By Altman it has at least b
// distances, none D. In a counterexample it therefore has exactly
// b distances, comprising the full non-D spectrum. By Fishburn,
// Y is a regular 2b-gon or a regular (2b+1)-gon minus one vertex.
// Normalize its circumcircle to radius one. Fix ANY diameter
// pair pq of X. Neither p nor q can be in conv(Y), since every y
// is at distance strictly less than D from the opposite pole and
// the disk interior is convex. In particular they are not at the
// center of the circle (both polygon models contain the center).
// A circle about either pole intersects Y's circle at at most two
// points. Each pole sees 2b points, all at the b subdiameter
// labels, so each label appears twice. Reflection across the
// radius line through the pole permutes these pairs without any
// fixed vertices of Y.
//
// For a regular 2b-gon these axes pass through edge midpoints:
// the extreme vertex projections on a pole's unit direction are
// +/-c for c=cos(pi/(2b)). At pole radius a the squared distance
// range is then 4ac. The full chord spectrum has squared range
// 4c^2, so both pole radii are c<1, contradicting |pq|=D>=2.
// In the odd polygon with one vertex missing, a reflection that
// permutes Y preserves the full regular polygon and fixes the
// missing vertex. Put it at (1,0). At pole signed coordinate a
// on the x-axis, each double distance is 1+a^2-2a*cos(j*theta),
// 1<=j<=b, theta=2*pi/(2b+1). The squared chord labels are
// 2-2*cos(j*theta) (every label survives deletion of one vertex).
// Equality of nonzero ranges forces |a|=1. A pole on the circle
// sharing any chord length with the regular polygon must itself
// be one of its vertices (matching angular differences up to
// sign). Therefore both poles are the missing vertex, impossible.
//
// Let F be the set of endpoints of diameter pairs. Any x not in F
// with an L-mate y is uniquely exposed in the set X minus F by the
// tangent to the closed L-disk centered at y: that disk contains
// X minus F, whether or not y itself belongs to F. Hence it suffices
// that at least 2b vertices outside F have positive L-degree.
//
// Star application. Let p be the common endpoint and H=X minus p.
// The earlier arc lemma (commit 418041d) gives the set U of middle
// L-neighbors of p: all U are L-isolated within H. Let e<=2 be the
// number of other L-neighbors of p. Since all H distances are <=L,
// m(L)=|U|+e+m_L(H minus U)<=n+1 by the planar diameter bound.
// If m(L)>n then equality holds, giving e=2 and
// m_L(H minus U)=|H minus U|. Its L-graph can have no isolate:
// removing one would violate the diameter bound on the remainder.
// Thus every vertex has an L-mate, independently of the number of
// diameter rays. There are n-d-1 nonendpoint vertices, all exposed.
// For n>=11 and d=2, the sufficient condition applies: when n=2k+1
// we have b=k-1 and n-3=2k-2; when n=2k we have b=k-2 and
// n-3=2k-3. For n even and d=3 we again have b=k-2 and n-4=2k-4.
// Orders <=10 are covered by prior small-order results. The
// odd three-ray star and the nonstar two-edge case are not covered
// in general (in the latter, L-isolates are not excluded).
//
// Regression checks for exact integer budgets and scope; these
// do not replace the polygon classification or geometric proof.
import assert from "node:assert/strict";
let checks=0;
for(let n=11;n<=10000;++n){
  const k=Math.floor(n/2), p=n%2;
  const B=d=>Math.floor((n*(n-1)/2-d)/(n+1));
  assert(B(2)===k-2+p && B(2)>=4 && n-3>=2*B(2));
  ++checks;
  if(!p){assert(B(3)===k-2 && n-4===2*B(3));++checks;}
  else{assert(n-4<2*B(3));++checks;}
}
console.log({checks});
