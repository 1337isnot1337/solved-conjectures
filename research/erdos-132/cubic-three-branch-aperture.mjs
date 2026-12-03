// Erdős #132 | Erdős dot 2 | Partial: cubic three-branch aperture.
//
// A cubic squarefree maximal-length profile has three factor lines at
// winding 1, and three at winding 2. At an apex using three distinct
// lines of one winding, write its oriented edge polynomials F_j.
// On the unit circle they are proportional, via a common nonvanishing
// function, to u_j B_{a_j}(z)^s, where |u_j|=1, s=+1 for winding 1,
// s=-1 for winding 2, and B_a(z)=(z-a)/(1-conj(a)*z).
// Indeed, factor out all three outside factors at winding 1, or all
// three inside factors at winding 2. Equal moduli fix the three scales.
//
// Theorem (uniform aperture constraint). Suppose the three edges are
// collision-free at every primary phase and their directions at each
// phase lie in an arc of width <= Theta < 2*pi/3. Label the three in
// their fixed order along that arc. Put rho_ij=|B_{a_i}(a_j)| and
// h_ij=2*asin(rho_ij). Normalize a_2 to 0 by a disk automorphism and
// denote the new roots by b_1,0,b_3. Define
// eta = 2*Arg(1-conj(b_1)*b_3), taking the principal Arg. Then
//
//   Theta > h_12 + h_23 + h_13 + s*eta.
//
// Conversely, for this prescribed order and winding, any Theta below
// 2*pi/3 satisfying the strict inequality permits a collision-free
// local three-branch star of that uniform aperture, by choosing the
// constants u_j. This converse makes NO assertion about other edges,
// other vertices, diameter profiles, or a conjecture counterexample.
//
// Proof. A common reparameterization by a disk automorphism changes each
// B_a only by a unimodular constant after transforming its root. Thus
// normalize the middle root to 0, absorbing those constants into u_j.
// For any b_i,b_j, write w=B_{b_i}(z), u=B_{b_i}(b_j), and
// E=1-conj(b_i)*b_j. Direct substitution gives
// B_{b_j}(z)/B_{b_i}(z)=(E/conj(E)) B_u(w)/w.
// On the unit circle the latter quotient without the constant has the
// continuous argument eps_ij(z)=-2*Arg(1-conj(u)*w), whose exact range
// is [-h_ij,+h_ij]: the argument extrema are tangent rays from 0 to
// the circle of radius |u| centered at 1. There is no ambiguity in
// this Arg since the circle is in the open right half-plane.
//
// With b_2=0 the central constants for 12 and 23 are 1. The central
// constant for 13 is exp(i*eta). The product identity of the three
// quotients gives eps_12+eps_23-eps_13=eta modulo 2*pi. It holds
// exactly as an identity in R: scale b_1,b_3 continuously to zero
// while keeping b_2=0. All eps and eta are continuous along this
// deformation, and the difference is exactly zero at all roots 0.
//
// Collision-freeness and Theta<2*pi/3 imply a unique circular gap >pi:
// otherwise every cyclic gap is itself the minor separation of its
// two endpoints, so all gaps <=Theta and their sum <2*pi. Its
// complement gives the fixed order, with positive continuous lifts
// d_12,d_23, and d_13=d_12+d_23 <=Theta. Write
// d_12=A+s*eps_12 and d_23=B+s*eps_23; A and B are constants by
// continuity. Strict separation at the phases of minimum increments
// gives A>h_12, B>h_23. The identity makes the exact maximum of
// d_13 equal to A+B+s*eta+h_13, proving the bound. Conversely use
// constants A>h_12 and B>h_23 close enough to these lower endpoints,
// chosen by picking the relative phases of consecutive u_j. The
// increments are positive and their sum never exceeds Theta. QED.
//
// Application. If L(z)/D(z)>=lambda>1/sqrt(3) for all primary phases,
// every neighbor pair has minor angular separation <=
// Theta=2*asin(1/(2*lambda))<2*pi/3 (chord length <=D). As above the
// three neighbors must lie in a unique short arc. In particular this
// applies when L and D share a normalized profile and L/D>1/sqrt(3).
// For EVERY ordering tested, exclusion is guaranteed if
// h_12+h_23+h_13-|eta|>=Theta. One may bound
// |eta|<=2*asin(rho_12*rho_23) for a given middle root using the same
// tangent-ray bound, since |b_1|=rho_12, |b_3|=rho_23.
// For example, if the orbits normalize to -1/3,0,1/3, the phase
// correction is zero for every order (Möbius maps with real coefficients
// send each possible middle root to zero). The sum is
// 4*asin(1/3)+2*asin(3/5)>2*pi/3, since 1/3>sin(pi/12) and 3/5>1/2.
// Thus no uniformly long star with these three roots has all three lines.
//
// This is a local three-line obstruction. A component using all three
// lines need not use all three at one vertex, and the conjecture for
// unrestricted point sets remains open.
//
// https://www.erdosproblems.com/132
// https://github.com/1337isnot1337/solved-conjectures/commit/446e9e964d4770dc0ec230a794d748fc86f3f4c1
//
// Run with node. Floating-point regressions stress the lift identity and
// the sharp local construction. The displayed algebra proves the bound.
import assert from "node:assert/strict";
const add=([a,b],[c,d])=>[a+c,b+d], sub=(x,[a,b])=>add(x,[-a,-b]);
const cj=([a,b])=>[a,-b], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const mod=([a,b])=>Math.hypot(a,b);
const div=(x,y)=>mul(x,cj(y)).map(v=>v/mod(y)**2);
const arg=([a,b])=>Math.atan2(b,a), one=[1,0], zero=[0,0];
const bl=(a,z)=>div(sub(z,a),sub(one,mul(cj(a),z)));
const h=(a,b)=>2*Math.asin(mod(bl(a,b)));
const epsilon=(a,b,z)=>-2*arg(sub(one,mul(cj(bl(a,b)),bl(a,z))));
let samples=0, localStars=0;
for(let i=1;i<=9;i++) for(let j=1;j<=9;j++) for(let k=0;k<12;k++){
  const a=[i/10,0], b=[j/10*Math.cos(k*Math.PI/6),j/10*Math.sin(k*Math.PI/6)], mid=zero;
  const eta=2*arg(sub(one,mul(cj(a),b)));
  const h12=h(a,mid),h23=h(mid,b),h13=h(a,b);
  for(const s of [-1,1]){
    const floor=h12+h23+h13+s*eta;
    const witness=(floor<2*Math.PI/3);
    const slack=(2*Math.PI/3-floor)/4;
    for(let p=0;p<64;p++){
      const z=[Math.cos(p*Math.PI/32),Math.sin(p*Math.PI/32)];
      const e1=epsilon(a,mid,z),e2=epsilon(mid,b,z),e3=epsilon(a,b,z);
      assert(Math.abs(e1+e2-e3-eta)<1e-10);
      if(witness){
        const d1=h12+slack+s*e1,d2=h23+slack+s*e2;
        assert(d1>0 && d2>0 && d1+d2<=floor+2*slack+1e-10);
        ++localStars;
      }
      ++samples;
    }
  }
}
console.log({phaseChecks:samples, constructedStarPhaseChecks:localStars});
