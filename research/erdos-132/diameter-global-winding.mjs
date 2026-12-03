// Erdős #132 | Erdős dot 2 | Partial: global diameter winding.
// This deals with arbitrary polynomial degree in part 1, and cubic
// shared-top profiles in part 2. It does not settle #132.
//
// 1. Global, rather than componentwise, winding constraint.
// In a collision-free weak polynomial motion where the original
// diameter label stays maximal at all unit phases, orient each diameter
// edge once for all. For any two diameter edges e,f, their quotient
// F_e(z)/F_f(z) on the unit circle has modulus 1 and winding ZERO,
// hence every diameter edge in the whole motion has the SAME winding.
//
// Proof. If the edges meet, orient them temporarily from the common
// endpoint; their two other endpoints are distinct and at distance at
// most D. The unit quotient avoids 1 and lies entirely in one of the
// angular intervals (0,pi/3] and [-pi/3,0). Indeed the chord from 1
// to the quotient has length <=1, and the quotient is continuous.
// In fact its range has angular span strictly less than pi/3 by
// compactness and avoidance of 1. Reorienting multiplies by -1 and
// does not change winding or the angular span.
//
// If e,f are disjoint, at each phase they cross properly. Here is a
// proof to include degeneracy: each of the four endpoints is an
// extreme vertex of the quadrilateral because its squared distance
// to its own partner is maximal and squared Euclidean distance to
// that partner is strictly convex. They must be the diagonals, since
// otherwise the diagonals' total length would strictly exceed the
// two opposite sides' total 2D by the triangle inequality at the
// intersection of diagonals. Thus their quotient avoids BOTH real
// directions, and its image is contained in one open semicircle.
// Compactness makes its angular span strictly less than pi. In both
// cases a continuous logarithm exists on the image, proving winding 0.
//
// The hypothesis that the original diameter label stays maximal
// is automatic for a collision-free weak realization of a putative
// counterexample: if an original subdiameter label ever became maximal
// (even tied), Hopf–Pannwitz at that phase bounds its original
// multiplicity by n. The prior normalizing gcd argument deals with
// primary collisions and is not needed for the direct lemma here.
//
// 2. Cubic consequence. For two distinct same-winding cubic spectral
// lines of one profile, there is exactly one exchange of reciprocal
// orbits a and b, as in the cubic bisector guard. The quotient is
// a constant phase times B_a/B_b or its inverse. After normalizing one
// root to zero its exact argument oscillation is
// 4*asin(rho(a,b)), rho being pseudohyperbolic distance; see the
// three-branch aperture proof. Thus such lines cannot both be used
// for diameter edges if rho >= 1/sqrt(2), even in disjoint components.
// In particular the incident case demands rho < sin(pi/12). These
// statements concern the exchanged roots, not the common actual root.
// If all root pairs meet the first lower threshold, only one diameter
// factor line occurs; if all meet the second, each connected diameter
// component uses only one line (different components may differ).
//
// There is a further global restriction if the two largest original
// lengths L<D share a squarefree profile whose three roots are not on
// one hyperbolic geodesic. For any L-component with more edges than
// vertices, Hopf–Pannwitz supplies a D edge INTERNAL to the component
// (L is second-largest). Every internal pair difference is a sum along
// a path, hence in the span of the L factor lines actually used there.
// In the extreme windings the span is just the single line. In the
// middle windings the prior span lemma says no line of this profile
// in the entire middle-winding span has a different winding;
// independence also says any line in the narrower component span must
// be one of the lines actually used. Therefore:
//
//  * ALL excess L-components have winding equal to the single global
//     diameter winding, even if different L-components are disconnected.
//  * Each such component uses at least one factor line occurring among
//     the global diameter edges. If the diameter uses only one line,
//    every excess component must use that line.
//
// These conditions do not preclude excess in the remaining winding,
// and the differing-profile and rigid cases are not settled.
//
// Sources: https://www.erdosproblems.com/132
// https://github.com/1337isnot1337/solved-conjectures/commit/575230ae28455c7b8ddd804d4346ddda6450bfa8
// https://github.com/1337isnot1337/solved-conjectures/commit/83b5e874b374a760aceb4b9bee214192c5e6ad0d
//
// Exact planar regression: for all subsets of up to 4 distinct points
// needed here in a 6x6 grid, verify the two geometric sublemmas. The
// argument above is analytic and does not depend on this finite check.
import assert from "node:assert/strict";
const P=Array.from({length:36},(_,i)=>[i%6,Math.floor(i/6)]);
const sub=([a,b],[c,d])=>[a-c,b-d], dot=([a,b],[c,d])=>a*c+b*d;
const ds=(a,b)=>{const u=sub(a,b);return dot(u,u)};
const det=([a,b],[c,d])=>a*d-b*c;
const orient=(p,q,r)=>det(sub(q,p),sub(r,p));
let triples=0,quadruples=0,angles=0,crossings=0;
for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)
for(let k=j+1;k<P.length;k++){
  ++triples;
  const a=[P[i],P[j],P[k]];
  for(let r=0;r<3;r++){
    const p=a[r],q=a[(r+1)%3],s=a[(r+2)%3],D=ds(p,q);
    if(D===ds(p,s)&&D>=ds(q,s)){
      assert(2*dot(sub(q,p),sub(s,p))>=D); ++angles;
    }
  }
  for(let m=k+1;m<P.length;m++){
    ++quadruples;
    const b=[...a,P[m]];
    for(let q=1;q<4;q++){
      const [x,y]=[1,2,3].filter(c=>c!==q);
      const [p,r,u,v]=[b[0],b[q],b[x],b[y]],D=ds(p,r);
      if(D!==ds(u,v)||[ds(p,u),ds(p,v),ds(r,u),ds(r,v)].some(t=>t>D))continue;
      assert(orient(p,r,u)*orient(p,r,v)<0);
      assert(orient(u,v,p)*orient(u,v,r)<0);
      ++crossings;
    }
  }
}
console.log({triples,quadruples,incidentDiameterAngles:angles,disjointDiameterCrossings:crossings});
