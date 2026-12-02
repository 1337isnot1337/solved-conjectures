// Erdős #132 | Erdős dot 2 | Partial: every sub-runner-up label.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Previous third-label result: 4646d30; general large-distance
// work: https://arxiv.org/abs/1103.0412
//
// Let X have diameter D and runner-up L. Let R be the set of
// points that are not diameter endpoints and have an L-mate
// that is also not a diameter endpoint. Fix a diametral segment
// pq, and denote the R chains by U,V in cyclic order p,U,q,V.
// For EVERY label d<L, the number of d-pairs between U,V is
// at most 2*min(|U|,|V|)-2 when R is nonempty. If d>=2L-D,
// this counts all d-pairs within R. The previous third-label
// turn bound may be sharper for its particular label.
//
// More generally: let A be a matrix satisfying strict anti-Monge
// A[i,j]+A[k,l]>A[i,l]+A[k,j] whenever i<k,j<l, and let every
// row and column attain the common maximum L. In each row and
// column A strictly increases up to the first L cell, is constant
// on the L interval, then strictly decreases. This statement uses
// a maximum anywhere in the intervening column or row, not a
// unit step of the L path, so jumps between components cost nothing.
//
// Proof: distinct L-cells cannot be incomparable coordinatewise;
// otherwise the other diagonal would sum strictly above 2L.
// In particular each row and column has an L interval, since a
// column (or row) between two L entries must also attain L and
// its L cell cannot be earlier/later in the other coordinate.
// The L path begins at (1,1) and ends at the last diagonal cell:
// the first row and first column both have some maximum and their
// L-cells would be incomparable unless (1,1) is maximal, and
// likewise at the end.
//
// Suppose A[i,j] is right of its row interval, and b is any
// column from the interval's right endpoint through j-1.
// If b is the endpoint then A[i,b]=L>A[i,j]. Otherwise an
// L witness A[k,b] must have k>i: it cannot be in row i, and if
// k<i it is incomparable with the endpoint in row i. Therefore
// A[i,b]+A[k,j]>A[i,j]+L, and A[k,j]<=L implies A[i,b]>A[i,j].
// This proves strict decrease to the right. Reverse both orders
// for strict increase to the left; transpose for columns.
//
// A submaximal label appears at most once on each side of an
// L interval, so at most twice per row or column. The first row
// and last row each lack one side; when there is only one row
// it has no submaximal cells. Therefore the total count is <=
// 2 times the smaller dimension minus 2. More finely, if a cell
// is the k-th distinct sub-L label in decreasing order, it is at
// most k positions from its L interval, in BOTH coordinates:
// all strictly intervening sub-L entries are different and larger.
//
// For the geometric application, 4646d30 proves R and p,q are
// strictly convex and every L-edge in R crosses pq, so each
// matrix row and column has an L entry. Splitting intersecting
// diagonals in the corresponding convex quadrilateral proves
// strict anti-Monge. The same-side exclusion for d>=2L-D follows
// because D+|xy| is strictly below the mixed diagonal sum <=2L
// in p,x,y,q (swap p and q for the other side). Thus a small
// core rank bound now holds for an entire interval of lengths,
// not just the third largest. Distances incident to X minus R
// can still raise every multiplicity above n; no full solution.
//
// Exact stress test of the index bound in strictly anti-Monge
// distance matrices abstractly realized by two perpendicular
// projections: A[i,j]=-(x_i-y_j)^2 with increasing coordinates.
// Gap choices produce both diagonal and unequal spacings.
import assert from "node:assert/strict";
let checks=0, classes=0;
for(let mask=1;mask<1024;++mask){
  const x=Array.from({length:10},(_,i)=>i).filter(i=>mask>>i&1);
  const A=x.map(i=>x.map(j=>-((i-j)**2)));
  const f=new Map();
  for(let i=0;i<x.length;++i)for(let j=0;j<x.length;++j)
    if(i!==j)f.set(A[i][j],(f.get(A[i][j])??0)+1);
  const vals=[...f.keys()].sort((a,b)=>b-a);
  for(const [rank,d] of vals.entries()){
    assert(f.get(d)<=2*x.length-2);
    for(let i=0;i<x.length;++i)for(let j=0;j<x.length;++j)
      if(A[i][j]===d)assert(Math.abs(i-j)<=rank+1);
    ++classes;
  }
  ++checks;
}
console.log({checks,classes});
