// Erdős #132 | Erdős dot 2 | Partial, not a resolution.
// Strict Monge structure in the unique-diameter equality staircase.
// Sources: https://www.erdosproblems.com/132
// https://arxiv.org/html/2505.04283v5#S2
// Structure and arc charges: commits 5193bd6 and 6ad74d2 in this repo.
//
// Let pq be the unique diameter D and let L<D occur n+1 times.
// Use the earlier staircase reduction: middle L-neighbors of p,q
// are leaves; remove their h vertices to obtain the strictly convex
// core K, with cyclic order p,u1,...,us,q,v1,...,vt. Assume s,t>=2.
// The L-edges across U,V form a unit-step monotone path from (1,1)
// to (s,t); the pole L-mates are (us,v1) for p and (u1,vt) for q.
// Let I be the number of excess steps within interior direction
// runs, i.e. sum (run_length-1) excluding the first and last runs.
// Let r be the third-largest distance in the FULL set, and Q the
// number of r pairs within U or within V. Then
//                 m(r) <= |K| + 5 - I + Q.
// Moreover Q=0 if r>=2L-D. In that regime h+I>=5 suffices for
// m(r)<=n, without any lower bound on s,t beyond 2. The cutoff
// holds automatically if D>=3L/2, since any nonpole core vertex has
// at least one sub-L pole distance and their sum is at least D,
// so r>=D-L. If a nonpole core vertex is unmarked, both its pole
// distances are sub-L; then D>=4L/3 already suffices via r>=D/2.
//
// Proof. Put M[i,j]=|ui-vj|. For a<b,c<d, the strict quadrilateral
// inequality M[a,c]+M[b,d]>M[a,d]+M[b,c] follows by splitting the
// crossing diagonals at their intersection and using triangle
// inequalities. The L entries in each row and column are intervals.
// If (i,j) is strictly to the right of its row interval, the step
// from j-1 to j is made in some row k>i. Both step entries are L,
// so strict Monge gives M[i,j-1]>M[i,j]. Also the step from row i
// to i+1 is made at some column l<j. Applying Monge to those two
// rows and columns l,j gives M[i+1,j]>M[i,j]. These steps exist:
// the final row reaches column t and the final column reaches s.
// Reversing both indices handles entries to the left. Therefore
// if M[i,j]=r, both indicated neighbors (toward the staircase)
// MUST equal L; there is no label strictly between r and L.
// Such a cell is the missing corner of a unit square whose other
// three cells are successive path vertices at a direction change.
// For example on the right, M[i,j-1]=M[i+1,j]=L forces the path to
// pass through (i+1,j-1), not the off-path cell (i,j). Consequently
// distinct cross pairs at r charge to distinct turns.
//
// Every pair of consecutive U vertices shares an L-mate v on the
// stair. In quadrilateral p,ui,ui+1,v the diagonal inequality and
// the two equal distances to v give |p-ui+1|>|p-ui|. Applying it
// to ui,ui+1,q,v gives |q-ui|>|q-ui+1|. Interchanging the chains
// gives strictly monotone distances from either pole on V too.
// Hence the poles add at most four r pairs. For a same-side pair
// ui,uj, the quadrilateral p,ui,uj,q gives
// D+|ui-uj| < |p-uj|+|q-ui| <= 2L, covering the cutoff for Q.
//
// For the removed leaves use the earlier arc charging argument:
// strict convexity of squared distance along each pole's arc
// implies that one r-hit from a core point consumes an L incidence
// at an extreme, and two hits consume both. There are no r-hits
// between arc leaves. Opposite poles consume none (their L-mates
// are not the extremes of the other arc). Thus the charge budget B
// is the sum of stair degrees at the first and last row and column.
// Every visited cell contributes to each boundary it lies on. The
// four boundary intervals consist of the first and last direction
// runs (lengths a,b), plus the initial cell in each of the two other
// intervals. Therefore B=a+b+4, with corner cells counted per
// incidence. If the path has T turns, then its step count is
// s+t-2=a+b+(T-1)+I, so B+T=|K|+1-I. Adding at most four pole pairs
// and Q proves the stated bound. With absent arcs their charge
// budgets can be omitted entirely. The r<2L-D case is not settled:
// same-side r multiplicities can survive and are not controlled
// by strict Monge for the cross matrix. Neither is arbitrary
// m(L) outside the equality regime settled.
//
// Exhaustive combinatorial checks of the budget, and of the
// bijection between missing corners and turns. No geometry is
// inferred from enumeration; the inequalities above prove it.
import assert from "node:assert/strict";
let paths=0,corners=0;
function check(s,t,w){
  const key=(i,j)=>i+":"+j;
  const P=new Set([key(1,1)]);
  let i=1,j=1;
  for(const c of w){if(c==="u") ++i; else ++j;P.add(key(i,j));}
  let B=0,C=0;
  for(let i=1;i<=s;++i)for(let j=1;j<=t;++j){
    if(P.has(key(i,j))) B+=(i===1)+(i===s)+(j===1)+(j===t);
    else if((P.has(key(i,j-1))&&P.has(key(i+1,j)))||
            (P.has(key(i,j+1))&&P.has(key(i-1,j)))) ++C;
  }
  const runs=w.match(/u+|v+/g);
  const I=runs.slice(1,-1).reduce((a,b)=>a+b.length-1,0);
  assert(C===runs.length-1);
  assert(B+C===s+t+3-I);
  ++paths;corners+=C;
}
for(let s=2;s<=8;++s) for(let t=2;t<=8;++t) {
  function visit(i,j,w){
    if(i===s&&j===t) check(s,t,w);
    if(i<s)visit(i+1,j,w+"u");
    if(j<t)visit(i,j+1,w+"v");
  }
  visit(1,1,"");
}
console.log({paths,corners});
