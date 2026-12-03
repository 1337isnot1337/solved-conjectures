// Erdős #132: root guards for polynomial weak realizations.
// Partial research only. Erdős dot 2. No claim of a resolution.
//
// Setting: n>=5 distinct planar points, with original positive distance labels.
// A weak polynomial realization assigns complex polynomials to the vertices
// and preserves all equal-distance ties on |z|=1; one phase realizes the
// original set. Normalize by subtracting one vertex polynomial and dividing
// by the common gcd. Assume, for contradiction, every subdiameter label has
// multiplicity >n. Every injective phase keeps the original diameter label
// maximal by Hopf–Pannwitz, and those phases are dense. If any reduced phase
// has collisions, not all vertices collide, so the diameter label stays
// positive. Take the largest original label collapsed at that phase. All
// pairs of that label collapse; in each fibre containing such pairs they
// were original diameter pairs. Hopf–Pannwitz summed over fibres gives <=n,
// a contradiction. Hence the reduced motion is collision-free.
//
// For a positive label L, all edge polynomials in its graph have the same
// modulus on the unit circle. Pad them to a common homogeneous degree d,
// with infinity as a possible root; reverse-conjugation pairs every interior
// root a with 1/conj(a), including 0/infinity. The homogeneous product F F#
// is determined by |F| on the circle (it equals z^d |F(z)|^2 there). Thus the
// reciprocal-orbit multiplicities m_i of F are fixed by L. A factor line
// corresponds to choosing k_i roots inside in each orbit, 0<=k_i<=m_i;
// the winding w is sum(k_i), by the argument principle.
//
// Adjacent edges of the same label have the same winding: take their
// polynomials oriented away from the common vertex. Their quotient is
// circle-valued, avoids 1 by collision-freeness, and hence has winding 0.
// Each connected component C of an L-graph has a well-defined winding w.
// Every edge in C has the following common (homogeneous) divisor: in orbit
// i, at least max(0,w-d+m_i) copies of the inside root and at least
// max(0,m_i-w) copies of the outside root. These bounds are exact over all
// admissible choices. All vertex differences in C have that divisor,
// by summing differences along paths (including divisibility at infinity).
//
// If L is a subdiameter label, some component C has more edges than
// vertices. In that C there is a pair at STRICTLY larger original length,
// since otherwise its L-edges are diameter edges of C and number <=|C|.
// The larger pair inherits the complete forced divisor of C. This
// conclusion holds at every primary phase, comparing lengths at that phase:
// the L-edges and their components stay fixed as labelled edge sets, and
// applying Hopf–Pannwitz to C again finds a strictly longer pair there.
// A dominant orbit, m_i>d/2, contributes at least 2*m_i-d roots to the guard,
// independently of w (the actual inside/outside split can change with C).
//
// Cubic consequences:
// 1. Triply repeated non-diameter profiles cannot occur. For such a
//    profile there is only one factor line per winding. For the largest
//    original label of that profile, any larger pair in an excess
//    component has that very same factor line and thus belongs to the
//    same normalized profile. That contradicts maximality, unless its
//    largest label is the original diameter. Here normalized profile
//    means the circle modulus divided by the length at the original phase.
//    The same argument shows that ANY profile with a unique factor line
//    for each winding cannot have a non-diameter maximal label.
// 2. A cubic label with orbit profile {a,a,b}, a!=b, when subdiameter,
//    forces a strictly longer label containing a in an excess component.
//    If L is maximal in its normalized profile, the longer label belongs
//    to another profile. In winding 1 the guard includes the outside
//    root of a; in winding 2 it includes the inside root. Windings 0 and
//    3 have a unique factor line and cannot be excess for a maximal L.
// 3. Fix one primary phase. Ascend from a non-diameter double-orbit
//    label to a longer label sharing its double orbit, using (2)'s
//    forced-divisor assertion, which also applies to nonmaximal labels.
//    At each subsequent repeated non-diameter label continue using its
//    own dominant orbit (triple-repeat labels use the all-roots guard).
//    Strict length increase ensures the chain ends at D or at a
//    squarefree profile. No cycle of same-winding wedge transitions
//    can substitute for this separate, strictly increasing chain.
// 4. If the second-longest label has a double orbit a, the diameter
//    profile must contain a, and some diameter edge with the correct
//    actual root occurs inside an excess component, not merely anywhere.
//    More precisely m_2 <= n + 2 q where q counts the diameter edges
//    inside excess second-distance components; all those edges carry
//    the corresponding guards. Apply Vesztergombi's m_2 <= v+2m_1
//    inside each excess component (D and L are its top two distances),
//    and <=v on every other component. No diameter edge is counted twice.
//
// The larger edge need not itself have a repeated orbit (unless imposed
// separately); different connected components may have different windings.
// This does not rule out cubic weak realizations in general, let alone
// rigid configurations, and is not a proof of the conjecture.
//
// Sources:
// https://www.erdosproblems.com/132
// https://doi.org/10.1016/0166-218X(94)00046-G
// https://doi.org/10.1016/0012-365X(95)90202-8
// https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7347734982
//
// Run: node cubic-root-guards.mjs
// Exact integer regression for the finite choice calculus only; the proof
// above, not this check, gives the arbitrary-degree assertion.
import assert from "node:assert/strict";

function* partitions(n, max=n) {
  if (n===0) { yield []; return; }
  for(let x=Math.min(n,max);x>=1;--x)
    for(const t of partitions(n-x,x)) yield [x,...t];
}
function* vectors(ms, i=0, v=[]) {
  if (i===ms.length) { yield v.slice(); return; }
  for(let a=0;a<=ms[i];++a) { v.push(a); yield* vectors(ms,i+1,v);v.pop(); }
}
let groups=0, coordinates=0;
for(let d=1;d<=13;++d) {
  for(const ms of partitions(d)) {
    const ws=Array.from({length:d+1},()=>[]);
    for(const v of vectors(ms)) ws[v.reduce((a,b)=>a+b,0)].push(v);
    for(let w=0;w<=d;++w) {
      const vs=ws[w]; assert(vs.length>0); ++groups;
      for(let i=0;i<ms.length;++i) {
        const m=ms[i], lo=Math.max(0,w-d+m), hi=Math.max(0,m-w);
        assert(Math.min(...vs.map(v=>v[i]))===lo);
        assert(Math.min(...vs.map(v=>m-v[i]))===hi);
        assert(lo+hi>=2*m-d);
        ++coordinates;
      }
      if(d===3 && ms[0]===3) assert(vs.length===1);
      if(d===3 && ms[0]===2) {
        if(w===1) assert(vs.length===2 && vs.every(v=>v[0]<=1));
        if(w===2) assert(vs.length===2 && vs.every(v=>v[0]>=1));
        if(w===0 || w===3) assert(vs.length===1);
      }
    }
  }
}
console.log({degreeLimit:13, windingGroups:groups, guardCoordinates:coordinates});
