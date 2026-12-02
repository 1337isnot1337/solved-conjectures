// Erdős #132 | Erdős dot 2 | Partial: third distance on the forest core.
// Original: https://doi.org/10.1016/0166-218X(94)00046-G
// Catalogue: https://www.erdosproblems.com/132
// Compare 3ef4be0 (one staircase), 9767f97 (nonendpoint forest),
// and https://arxiv.org/abs/1103.0412 (general convex large distances).
//
// Let D>L>r be the three largest distances in X. Let R be the
// nonendpoints of diameter pairs that have an L-mate which is
// also a nonendpoint. Fix a diameter pq, and order the two R
// chains as p,U,q,V around the hull. If R is nonempty, there
// are at most |R|-2 r-pairs between U and V. If r>=2L-D, this
// bound counts ALL r-pairs within R. It need not count enough
// of the full r-graph to settle the Erdős–Pach conjecture.
//
// Every R point is strictly exposed even in X: its L-mate
// has no D-contact, so its L-disk contains X and touches R
// at that point. Both p,q are exposed as diameter endpoints.
// Every L-edge in R crosses pq (9767f97) and all disjoint
// L-edges in R cross each other (they are diameters in R).
// Therefore in the side-to-side matrix A[i,j]=|ui-vj| the
// L-cells form a coordinatewise ordered list, using every row
// and column. A successive step in this list must be (1,0),
// (0,1) or (1,1): a larger gap skips a row/column entirely.
// The diagonal steps separate the connected components, with
// all other steps forming an ordinary staircase in each.
//
// Strict Monge inequality: if i<k and j<l,
// A[i,j]+A[k,l]>A[i,l]+A[k,j], from the crossing quadrilateral.
// Consider an r-cell (i,j) to the right of its row's L-interval.
// The adjacent column/row transitions j-1 -> j and i -> i+1
// exist, since j>1 and the last row reaches the last column.
// If the first transition is an ordinary horizontal step,
// its two L-cells belong to a row below i. Monge, comparing
// to that row, gives A[i,j-1]>r, hence it is L. Analogously
// an ordinary vertical step from i to i+1 forces A[i+1,j]=L.
// If both are ordinary, the r-cell is the missing corner
// at a turn of the staircase, as in 3ef4be0.
//
// Mixed transitions cannot occur for this r-cell. If i->i+1
// is diagonal, i ends a component, and the column immediately
// to the right of that row interval belongs to the next one.
// A forced L-value A[i,j-1] would thus require j-1->j to be
// diagonal too. Conversely if j begins a component, any row
// in that component or a later one has its rightmost L-entry
// at column >=j. So the row i of this off-right cell belongs to
// an earlier component. A forced L-value A[i+1,j] then puts i+1
// at the start of j's component,
// forcing i->i+1 diagonal. Thus in the both-diagonal case,
// i ends one component and j begins a later one. They must
// be adjacent components: otherwise choose an L-cell (k,l)
// in an intermediate component. Then i<k and l<j and Monge
// gives A[i,l]+A[k,j]>r+L. But both left labels are between
// different components, hence neither is L and both are <=r.
// This is impossible. Reversing indices handles left r-cells.
//
// Each ordinary turn gives at most one candidate, and each
// diagonal gap at most two, one per side. If component a has
// k_a edges (k_a+1 vertices), its turns are at most
// max(k_a-2,0). With c components and u one-edge components,
// the resulting bound is |R|-3c+u+2(c-1)<=|R|-2.
// A same-side pair xy is excluded when r>=2L-D: the convex
// quadrilateral p,x,y,q in its hull order has D+|xy| strictly
// below the mixed diagonal sum <=2L. All mixed distances to
// p and q are <=L because x,y are not diameter endpoints.
//
// Exhaustively checks the exact index bound on small abstract
// staircases. Geometry is established by the proof above.
import assert from "node:assert/strict";
let checks=0;
function run(i,j,w){
  const count=w.split("d").length;
  let turns=0;
  for(let k=1;k<w.length;++k)
    if(w[k-1]!=="d"&&w[k]!=="d"&&w[k-1]!==w[k])++turns;
  assert(turns+2*(count-1)<=i+j-2);++checks;
  if(i<8)run(i+1,j,w+"u");
  if(j<8)run(i,j+1,w+"v");
  if(i<8&&j<8)run(i+1,j+1,w+"d");
}
run(1,1,"");
console.log({checks});
