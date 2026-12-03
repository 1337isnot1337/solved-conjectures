// Erdős #132 | Erdős dot 2 | Partial cubic component structure.
// The claims apply even when no vertex uses three lines at once.
//
// Work with collision-free polynomial weak realizations as in the previous
// root-guard checkpoints. At homogeneous degree 3 take a connected
// component of a squarefree equal-length profile with three distinct
// spectral factor lines. Its winding is 1 or 2. Let the three inside
// representatives be a,b,c. Put I_t=Z-tW, O_t=W-conj(t)Z, B_t=I_t/O_t.
//
// 1. Coordinate structure and same-profile diameter guard.
// In winding 1 divide by the common rational denominator factor
// O_a O_b O_c. The three branch polynomials correspond to B_a,B_b,B_c.
// These are complex-linearly independent: after a disk automorphism
// avoiding 0 for all three inside representatives, each has a distinct
// simple pole. Any pair difference in the component is a sum of edges
// along a path and lies in their complex span H. Thus give each vertex
// three complex coordinates relative to one vertex: an edge of the
// selected label changes exactly one coordinate (its branch color).
//
// In H, the ONLY same-profile lines are the original three unless
// a,b,c belong to one hyperbolic geodesic. In that case there is exactly
// one additional line, the winding-3 factor. In detail:
// * The constant is not in span(B_a,B_b,B_c), by inspecting its poles.
// * A double product B_i B_j cannot be there. The coefficient of B_k
//   must vanish by its pole. If B_i B_j=u B_i+v B_j, evaluate at the
//   distinct inside zeros of B_i and B_j to get v=u=0.
// * The triple product can be there exactly if the 3x3 matrix of the
//   values B_j(a_i) at the three inside roots is singular. Necessity
//   follows by evaluating at these roots. Conversely a nonzero kernel
//   vector gives a nonzero numerator homogeneous cubic vanishing at
//   all three roots, hence a scalar multiple of I_a I_b I_c.
//   To compute singularity normalize b=0 by a disk automorphism,
//   absorbing the unimodular changes to the B_j. The matrix
//   has zero diagonal. Its two cyclic determinant products have
//   opposite nonzero numerators, and denominators 1-conj(a)c and
//   1-conj(c)a respectively (the other factors have middle root 0).
//   The sum vanishes iff conj(a)c is real, i.e. iff the normalized
//   roots lie on a line through 0, as asserted.
// The winding-2 statement is conjugate reciprocity: the only possible
// additional same-profile line is winding 0, in the geodesic case.
// In particular for nongeodesic roots, when D and L share a normalized
// profile, every diameter edge INTERNAL to this component changes just
// one of the three coordinates. For example no displacement supported
// on two colors can give an internal diameter. No statement is made
// about edges joining different components or about differing profiles.
//
// 2. Short mixed-cycle exclusion. At any phase with L>D/sqrt(2), no
// simple mixed-color cycle with at most five edges is possible in this
// component. On a cycle each color sum vanishes separately, hence each
// used color appears at least twice. A mixed 4-cycle alternates two
// colors and is a translate of the four points 0,u,v,u+v (after signs
// are chosen), with |u|=|v|=L. The longer diagonal is >=sqrt(2)*L
// by the parallelogram law, impossible. A mixed 5-cycle uses two colors
// of frequencies 3 and 2. The two edges of the latter color are
// opposite, and cannot be cyclically adjacent (that repeats a vertex).
// The two paths between those edges therefore use 1 and 2 edges of
// the first color, respectively. Their endpoints make a parallelogram
// whose edges in the first color have length L, since one side is
// literally the one-edge path and its translate joins the endpoints
// of the two-edge path. Same contradiction.
//
// Sharpness of the mixed-cycle threshold as a cycle-length test
// (not a counterexample to #132). Let a_j=0,1/1000,i/1000, and take
// branch edges V_j=u_j I_j O_k O_l with u_j=(1+i*t_j)/(1-i*t_j),
// t_j=0,1/100,2/100. Use six coefficient vertices
//   0, V_1, V_1-V_2, V_1-V_2+V_3, V_3-V_2, V_3.
// Their successive differences use colors 1,2,3,1,2,3. On the circle
// divide every point by the common nonzero value z O_1 O_2 O_3.
// Then each V_j becomes u_j B_{a_j}(z)/z, of modulus 1, within 0.043
// of 1 since |u_j-1|<=0.04 and |B_{a_j}(z)/z-1|<=2/999.
// The six points split into two groups, each within 0.129 of 0 or 1;
// their diameter is <=1.258<sqrt(2). Within each group every difference
// is V_i-V_j up to sign, which is nonzero since the minimum |u_i-u_j|
// is >0.019 by the two-angle rational parametrization, and B ratios
// shift the individual u_j by at most 2/999. Across groups they are
// separated by >=0.742. Thus this is a collision-free cubic motion
// having a mixed length-6 cycle all of whose edges are >D/sqrt(2).
// There are no chords of that same length: a cross-group chord
// gives a forbidden mixed 4-cycle (or directly a unit rhombus), and
// within-group chords are <1. These six edges alone do not give an
// excess component and no conclusion about the other labels follows.
//
// Sources: https://www.erdosproblems.com/132
// Prior aperture: https://github.com/1337isnot1337/solved-conjectures/commit/575230ae28455c7b8ddd804d4346ddda6450bfa8
//
// Exact Gaussian-integer regression for span membership. Inputs with
// b=0 use homogeneous outside factor W, represented by constant 1 in
// the affine chart. Clearing positive denominators does not change rank.
import assert from "node:assert/strict";
const qi=(a,b=0)=>[BigInt(a),BigInt(b)], zero=qi(0), one=qi(1);
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const conj=([a,b])=>[a,-b], isZero=([a,b])=>a===0n&&b===0n;
function pmul(a,b){
  const d=Array.from({length:a.length+b.length-1},()=>zero);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)
    d[i+j]=add(d[i+j],mul(a[i],b[j]));
  return d;
}
function det(m){
  if(m.length===1)return m[0][0];
  return m[0].reduce((s,v,i)=>{
    const q=mul(v,det(m.slice(1).map(r=>r.filter((_,j)=>i!==j))));
    return add(s,i%2?neg(q):q);
  },zero);
}
let checks=0, geodesic=0;
for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)
for(let c=-3;c<=3;c++)for(let d=-3;d<=3;d++){
  if((!a&&!b)||(!c&&!d)||(a===c&&b===d))continue;
  const roots=[qi(a,b),zero,qi(c,d)];
  const P=Array.from({length:8},(_,mask)=>{
    const f=roots.map((r,i)=>mask>>i&1?[neg(r),qi(10)]:[qi(10),neg(conj(r))])
      .reduce(pmul,[one]);
    return f;
  });
  const collinear=a*d===b*c;
  for(const j of [0,3,5,6,7]){
    assert(isZero(det([P[1],P[2],P[4],P[j]]))===(j===7&&collinear));
    ++checks;
  }
  if(collinear)++geodesic;
}
console.log({spanChecks:checks, geodesicTriples:geodesic});
