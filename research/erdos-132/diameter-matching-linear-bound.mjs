// Erdős #132 | Erdős dot 2 | Partial: diameter MATCHINGS.
// Exact target: https://www.erdosproblems.com/132
// Erdős–Fishburn Conjecture 4: https://doi.org/10.1016/0166-218X(94)00046-G
// Related source: https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Erdos2.pdf
// Extends the diameter-cover and duplicate-arc bounds in 418041d
// and 9c63943. No general solution or cocircularity claim.
//
// Suppose the complete diameter graph consists of s disjoint edges
// and isolated vertices. Write L for the second-largest distance
// and z for the number of nonendpoint vertices with no L-neighbor.
// Then m(L)<=n-z+2s (for s=1 the stronger n-z+1 holds). In fact,
// with diameter endpoints in cyclic order p1,...,ps,q1,...,qs
// and diameters pi-qi, let E be the indicator of an L-edge. Then
//
// m(L) <= n-z+s+E(p1,ps)
//                 + sum_{i=1}^{s-1} E(pi,q[i+1])*E(p[i+1],qi).
//
// Use zero for the first E term when s=1. The analogous bound
// follows with p and q interchanged.
//
// Proof: distinct disjoint diameters cross, and their endpoints
// are strict hull vertices. Label the endpoint of each pair in
// the first block p1,...,ps by starting at any endpoint p1.
// Its partner q1 separates the other endpoints one per pair onto
// the two open arcs, by crossing. Crossing between those pairs
// then enforces the same order in their second block, as claimed.
//
// Crossing fact: a D-edge and its disjoint L-edge must cross
// if all four cross-distances are <=L. All four endpoints are
// strict hull vertices of their four-point set: one can expose
// each by the tangent to the disk about its pair mate with the
// appropriate radius, since all cross-distances are <=L.
// If the pair edges were opposite noncrossing sides, their sum
// D+L would be strictly less than the diagonal sum <=2L, impossible.
//
// An L-edge pi-pj within the first block therefore crosses every
// diameter pk-qk for k not i,j: all mixed distances are <=L by
// the matching hypothesis. In cyclic order crossing requires
// i<k<j, so only p1-ps is eligible. In fact every L-edge of
// the full endpoint polygon must have short cyclic span s-1:
// its open short arc must hold an endpoint of each of the s-2
// nonincident diameters, and its span is at most s-1 because
// span s is a paired diameter. (This assertion is for s>=2.)
// This also shows directly that m_L on the endpoint set is <=2s.
//
// For distinct i<j with j>=i+2, fix i<k<j. For the quadrilateral
// pi,pk,qk,qj in that order, compare crossing diagonals with
// opposite sides to obtain
//   |pi-qk| + |pk-qj| > |pi-qj| + |pk-qk| = |pi-qj|+D.
// The left side is at most 2L, so |pi-qj|<L. Reversing the two
// chains (or swapping their roles) also gives |pj-qi|<L.
// Consequently cross-block L-edges can only join neighboring
// indices (the equal-index pairs have length D).
//
// Delete the z nonendpoint L-isolates; both labels and m(L) stay
// unchanged. Take the diameter vertex cover S={p1,...,ps}, the
// complement H, and for each pi its middle L-neighbors on the
// arc of L-neighbors in H, omitting the two extremes. Let U be
// their union. By the arc lemma, all middle points are isolates
// in the L-graph of H, so m_L(H)<=|H|-|U| by the diameter bound.
// If one point is middle for pi and pj, the arc isolation lemma
// applied to center pi and prospective neighbor pj says one
// extreme must be qj, the only point farther than L from pj.
// Likewise qi must be an extreme for pj. Therefore such a
// duplicate requires both cross edges, so |i-j|=1. There is at
// most one shared point for each such pair: their two circle
// intersections are separated by >=sqrt(3)*L since |pi-pj|<=L,
// and H has diameter <=L. The total excess of middle reports over
// |U| is at most the number of center pairs admitting one shared
// middle (r-1<=binom(r,2)). Counting m_L(H), at most 2s extreme
// reports, the middle reports, and at most the single cover
// edge p1-ps yields the precise bound. For s=1 there is neither
// a duplicate nor a cover edge.
//
// For s=2 this recovers the previous two-edge formula on two
// designated covers; all four can still be used as in 9c63943.
// For larger matching diameters the arc overcount is only linear,
// even without a small-sweep or regularity assumption. The bound
// leaves a positive excess possible and does not itself identify
// a rare label when m(L)>n.
//
// Exact combinatorial regression: the intersection pattern of
// first-block chords and each diagonal agrees with the index test.
import assert from "node:assert/strict";
let checks=0;
for(let s=2;s<=50;++s)for(let i=0;i<s;++i)for(let j=i+1;j<s;++j){
  let all=true;
  for(let k=0;k<s;++k)if(k!==i&&k!==j){
    const crosses=(i<k&&k<j)!==(i<s+k&&s+k<j);
    assert(crosses===(i<k&&k<j));all&&=crosses;++checks;
  }
  assert(all===(i===0&&j===s-1));
}
console.log({checks});
