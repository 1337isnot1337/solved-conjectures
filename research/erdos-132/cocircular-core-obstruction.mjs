// Erdős #132 | Erdős dot 2 | Partial: large arbitrary cocircular cores.
// Conjecture 4: https://doi.org/10.1016/0166-218X(94)00046-G
// Live entry: https://www.erdosproblems.com/132
// Difference-set 3/2 lemma (Freiman; elementary proof below):
// https://cseweb.ucsd.edu/~slovett/files/addcomb-survey.pdf#page=4
// Builds on cosine alignment in 5c34a33, not on a regularity assumption.
//
// Let Y be h cocircular points of an n-point set X, none an endpoint
// of any diameter of X. Let d be the diameter multiplicity, and
// b=floor((n(n-1)/2-d)/(n+1)). If h>b and 3h>5b+7, then there is
// a subdiameter distance of multiplicity <=n. In particular for
// every fixed epsilon>0, h>(5/6+epsilon)n suffices eventually.
//
// Suppose all subdiameter distances occur >=n+1 times, so there
// are at most b labels below the diameter. Let A be the angles of
// Y in R/(2pi Z). Its difference set S=A-A has size <=2b+1 since
// a nonzero chord determines at most two signed angles, both of
// which are in S. Our inequalities give |S|<3h/2.
// For each x=a-b0 in S, the sets A-a and A-b0 are in S and have
// intersection size >=2h-|S|>h/2. Therefore more than half of A
// is in A+x. For x,z in S, find w in A intersect (A+x) intersect
// (A-z), by the same half-size bound. Then w+z and w-x are in A,
// giving x+z in S. Thus S is a finite subgroup. Up to rotation Y
// is a regular N-gon with ell=N-h deletions, N=|S|. This is a
// deduction from the label cap, not an extra geometric premise.
//
// Each full-polygon chord already occurs in Y (its signed angular
// difference lies in S). Any diameter endpoint x is outside
// conv(Y), as all Y-to-mate distances are strictly smaller than
// the diameter. In particular x is not the center: h>2N/3 and
// h>=3 imply Y cannot fit in an open semicircle. Since h>b, some
// two Y vertices have equal distances to x. Reflection in its
// radius interchanges them and preserves the full polygon.
// Let M be the number of distinct projections of the full N-gon
// along that radius. We have M>=ceil(N/2); at most two projections
// are singletons (fixed vertices of reflection). Thus deleting ell
// vertices erases at most t=floor((ell+2)/2) projection levels,
// since every erased level other than at most two costs two
// deletions. This is stronger than spending an entire level per
// deleted vertex, which would only yield a 90-percent threshold.
//
// Compare the increasing lists of m=floor(N/2) full squared chord
// lengths and M virtual squared distances from x to the full
// polygon. At least m+M-b-t entries match in order (counting only
// matches to actually present Y distances). As in 5c34a33,
// more than (2+2(m+M))/5 matches guarantee a triple consecutive
// in both lists: each break requires an unmatched list entry.
// This strict bound holds since
//   3(m+M)-5(b+t)-2 >= 3N-5b-(5/2)(N-h)-7
//                     >= 3h-5b-7 > 0.
// Both lists are shifted and scaled cosines of the same step
// theta=2pi/N. Their consecutive triple determines the shift by
// T[j-1]-2cos(theta)T[j]+T[j+1]=2(1-cos(theta))*shift.
// The shifts 2 and 1+|x|^2 must agree on a unit polygon, so |x|=1.
// Matching any chord to a Y vertex puts x at a vertex of the full
// polygon. This holds for both endpoints of any diameter pair.
// The diameter is then a full-polygon chord, hence occurs in Y,
// contrary to the exclusion of diameter endpoints. QED.
//
// Applied to exactly two disjoint diametral pairs, 9c63943 gives
// at most three runner-up isolates outside the four endpoints
// in any counterexample. So if its exposed core of n-4-z points
// is cocircular, it is ruled out for n>=47 (b<=(n-2)/2 and
// 3(n-7)>5(n-2)/2+7). Noncocircular cores remain unresolved.
//
// Exact regression of the deletion inequality across all grids
// of at most 12 vertices, both reflection-axis types. Ties are
// encoded by integral angular indices, not floats.
import assert from "node:assert/strict";
let checks=0;
for(let N=3;N<=12;++N)for(let axis=0;axis<=1;++axis){
  const ids=Array.from({length:N},(_,i)=>{
    const r=((2*i-axis)%(2*N)+2*N)%(2*N);
    return Math.min(r,2*N-r);
  });
  const M=new Set(ids).size;
  for(let mask=0;mask<(1<<N);++mask){
    const ell=ids.filter((_,i)=>mask>>i&1).length;
    const remain=new Set(ids.filter((_,i)=>!(mask>>i&1))).size;
    assert(M-remain<=Math.floor((ell+2)/2));++checks;
  }
}
console.log({checks});
