// Erdős #132 | Erdős dot 2 | Partial: mixed cycles in shared top profile.
// Extends cubic-three-line-components.mjs. Not a proof of the conjecture.
//
// Setting: a collision-free cubic weak realization with a nongeodesic
// squarefree reciprocal-orbit triple for the second-largest original
// distance L. The largest original distance D has the same normalized
// profile. Take a connected L-component of winding 1 or 2. Work at the
// original phase. The prior three-line span lemma gives coordinates
// in the ambient complex span of the three branch lines, even if the
// component itself uses only two. Each L-edge changes one coordinate,
// and each internal D-edge also changes just one coordinate.
// CONSEQUENTLY EVERY MIXED DISPLACEMENT IN THIS COMPONENT IS STRICTLY
// SHORTER THAN L: mixed means its support has at least two coordinates;
// L,D are the top two original lengths, and neither can have that support.
//
// Theorem. In such a component:
// (i)  A mixed simple cycle cannot use any color exactly twice.
// (ii) If it uses a color exactly three times, consecutive occurrences
//      of that color on the cyclic word must be separated by at least two
//      edges of other colors. In particular the cycle has length >=9.
// Thus no mixed cycle has length <=7. At length 8 the only possible
// pattern of color counts is (4,4). A three-color cycle has length >=9.
// These exclusions do NOT require a lower bound on L/D.
//
// Proof. The sum in each coordinate on a cycle is zero, so each used
// color occurs at least twice. The following obstruction will be used:
// if the component contains p, p+u, p+v, p+u+v with u of one color
// and length L and v nonzero supported outside that color, both
// diagonals have mixed support. At the original phase v evaluates to a
// nonzero vector, because it is a difference of distinct vertices
// and the phase is collision-free. The parallelogram law gives one
// diagonal squared length at least L^2+|v|^2>L^2, a contradiction.
//
// (i) If a color occurs exactly twice, those steps are u,-u, and their
// tails and heads form the forbidden parallelogram. Indeed the path
// between them has no steps in that color. Its endpoint difference v
// is supported outside the color, and nonzero because the cycle is
// simple (two consecutive opposite steps would repeat a vertex).
//
// (ii-a) If two of the three occurrences are consecutive, their net
// displacement u is the opposite of the third and so has length L.
// The endpoints of this two-step path and the third edge make the
// same forbidden parallelogram; the intervening path uses only other
// colors and its displacement is nonzero by simplicity. This also
// excludes three consecutive occurrences, since the three then close
// a monochromatic loop within the mixed cycle.
//
// (ii-b) If two consecutive occurrences are separated by one edge,
// denote the three successive evaluated oriented steps by u,v,w,
// with u,w of the distinguished color and v of a different color.
// Both two-step displacements u+v and v+w have mixed support and
// must have lengths <L. Expanding squared norms and adding gives
// Re(v conjugate(u+w)) < -L^2. But the three same-color step vectors
// on the cycle sum to zero, so u+w is the opposite of the remaining
// step and has length L. Cauchy-Schwarz makes the strict inequality
// impossible. This proves (ii). The length claims are immediate by
// counting, except pure monochromatic cycles, which are not treated.
//
// Supplement: if a color occurs four times, its four equal-length
// vectors sum to zero and pair into opposites. Proof: when the sum of
// the first two is nonzero, the decomposition of that sum into two
// equal-length vectors is unique up to their order (intersection of
// two circles), hence the last two are the negatives of the first.
// When zero, both displayed pairs are opposite already. No cyclically
// consecutive pair in the SUBSEQUENCE of this color can be opposite:
// the intervening path is in other colors and again the four endpoints
// make the forbidden parallelogram, or repeat if intervening path is
// empty. Therefore the color subsequence runs around a nondegenerate
// parallelogram in its own coordinate. In particular any mixed 8-cycle
// would give two such parallelograms, not a path that backtracks in
// either coordinate. The argument does not settle whether they coexist.
//
// Remaining gaps: mixed cycles of length >=8, monochromatic cycles joined
// at vertices, components outside the shared-profile case, and arbitrary
// (possibly rigid) sets. More work is needed for the Erdős–Pach conjecture.
//
// https://www.erdosproblems.com/132
// https://github.com/1337isnot1337/solved-conjectures/commit/83b5e874b374a760aceb4b9bee214192c5e6ad0d
//
// Exhaustive exact regression for the cyclic color-count implications.
// It enumerates cyclic words modulo color relabeling up to length 11, not geometric
// realizations. The theorem and its assumptions are proved above.
import assert from "node:assert/strict";
function* words(n,w=[0],max=0){
  if(w.length===n){yield w;return;}
  for(let c=0;c<=Math.min(2,max+1);c++)
    yield*words(n,[...w,c],Math.max(max,c));
}
function admissible(w){
  const a=[[],[],[]];
  for(let i=0;i<w.length;i++)a[w[i]].push(i);
  if(a.filter(v=>v.length).length<2)return false;
  for(const v of a){
    if(v.length===1||v.length===2)return false;
    if(v.length===3)
      if(v.some((x,i)=>(v[(i+1)%3]-x+w.length)%w.length<3))return false;
  }
  return true;
}
const surviving=[];
let checked=0;
for(let n=3;n<=11;n++){
  let k=0;
  for(const w of words(n)){
    ++checked;
    if(!admissible(w))continue;
    ++k;
    const counts=[0,1,2].map(c=>w.filter(x=>x===c).length).filter(Boolean);
    assert(n>=8);
    if(n===8)assert(counts.length===2&&counts.every(c=>c===4));
    if(counts.length===3)assert(n>=9);
  }
  surviving.push([n,k]);
}
assert(admissible([0,1,0,1,0,1,0,1]));
assert(admissible([0,1,2,0,1,2,0,1,2]));
console.log({checked,survivingColorWords:surviving});
