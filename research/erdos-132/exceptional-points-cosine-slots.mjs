import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Source: Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4;
https://www.erdosproblems.com/132. Extension of checkpoint 69ea837.

Theorem (bounded perturbations of the two-ring averaging argument).
Normalize runner-up to 1, let D>1 be the diameter, and take p as
origin. Write A and B for the rings of radii 1 and D about p and
Q for the remaining k points, all of radius r<1. Let a=|A|, b=|B|,
n=a+b+1+k. In the core {p} union A union B, let delta<1 be the
smallest distance and alpha,beta its two ring chord angles.
Suppose its cross angular gap gamma at delta exists,
0<=2gamma<beta<=1/8 (radians), and the core minimum has
multiplicity > a+b+1 in the core. Then the conjecture holds if
  2k + k(k-1)/2 <= 4 + |a-b|.
In particular the argument tolerates one arbitrary exceptional site
in this regime, and two when the ring sizes differ. Q may introduce a
shorter global minimum; we do not assume delta is a minimum outside
the core. This is not a theorem for an arbitrary near-universal pin.

Proof. The earlier two-ring argument produces two realized labels
d_A=f(alpha +/- gamma) and d_B=f(beta +/- gamma), with the same sign
and f(t)^2=1+D^2-2D cos(t). In the core their combined multiplicity
is at most (a+b-2)+2min(a,b): the pair of alternate labels uses only
consecutive same-ring sites, and collectively uses at most one
cross neighbor per angular direction. This argument depends only
on the core, not on what points are in Q. Write g_A=alpha +/- gamma
and g_B=beta +/- gamma with that common sign.

New incidence bound: for any one q in Q, both labels combined give
at most four incidences to the core (even if q is arbitrarily
located inside the inner ring). Set s=sin(beta/2)<=1/16,
c=cos(beta/2), u=Ds, v=sqrt(1-u^2). Since D-1<=delta=2Ds,
D<=8/7, u<=1/14, and c,v>99/100. Both labels are less than 2/7:
as in 69ea837 their maximum square is <4u^2(1+2Dv)
 <=(1/49)*(23/7)<4/49. If q has an incidence to either ring, then
r=|q|>5/7 and it has no incidence to the pin at either label.
If it has a pin incidence then r<2/7, ruling out all its shell
incidences, so that case is already done.

Fix a target ring of radius R>=1. Each possible neighbor bearing
relative to the ray pq is either +t or -t, where t is uniquely
determined by its label; furthermore t<pi/2 because
cos(t)=(R^2+r^2-d^2)/(2Rr)>0. If two different distances are
realized on the same side, their absolute angular difference is
at least beta, the smallest angular spacing permitted on either
core ring. For 0<=t_1<t_2<=pi/2 and t_2-t_1>=beta one has
cos(t_1)-cos(t_2)>=1-cos(beta) (sin increases on this interval).

On the other hand the squared-distance difference is
  d_A^2-d_B^2 <= 2D*g_A*(alpha-beta),
using the derivative 2D sin(t)<=2D g_A on [g_B,g_A].
By arcsine's derivative and 2gamma<beta,
  alpha-beta <= 2(D-1)s/v,   g_A <= (2D/v+1/c)s.
Hence the difference of the bearing cosines on this target ring is
  (d_A^2-d_B^2)/(2Rr)
   <= 2s^2 * (D/r) * (2D/v+1/c) * ((D-1)/v)
   < 2s^2 = 1-cos(beta).
Indeed the three factors are at most 8/5, strictly below 7/2,
and strictly below 3/20, whose product is 21/25.
Contradiction. With the same label there is at most one neighbor
per side by the cosine equation. Thus each original ring supplies
at most two incidences to q, giving the asserted four total.
A bearing of zero may be assigned to either side; the same
difference estimate rules out a conflict on either assignment.

Add at most 4k incident pairs with exactly one end in Q, and
at most k(k-1)/2 with both ends there since the two labels differ.
The sum is <= 2n-4 - |a-b| + 2k + k(k-1)/2, at most 2n under
the stated hypothesis. Both labels still occur and are <1<D.
Thus at least one occurs on at most n pairs.

Limitations: larger beta can defeat the simple small-gap cosine
estimate, and the proof relies on obtaining the two labels from
an overfull core minimum. A core minimum near the n threshold but
made overfull only AFTER adding Q is not handled. Nor is arbitrary
distance multiplicity in non-tight regimes.

Numerical replay supplements the proof: scan the full tight angular
range up to 1/8 and all admissible pairs of cosine slots, including
near the minimum allowed exceptional radius.
*/
const f=(D,t)=>Math.hypot(D-1,2*Math.sqrt(D)*Math.sin(t/2));
let samples=0,coexist=0;
for(let j=1;j<=240;j++){
 const beta=j/1920,s=Math.sin(beta/2),
       L=1/(Math.cos(beta/2)-Math.sqrt(3)*s),U=1/(1-2*s);
 for(let i=0;i<=40;i++){
  const D=L+(U-L)*i/40,delta=2*D*s,alpha=2*Math.asin(delta/2);
  const gamma=2*Math.asin(Math.sqrt(Math.max(0,delta*delta-(D-1)**2))/(2*Math.sqrt(D)));
  for(const sign of [-1,1]){
   const dA=f(D,alpha+sign*gamma),dB=f(D,beta+sign*gamma);
   assert(dA>dB&&dA<2/7);
   for(const R of [1,D])for(let k=1;k<=20;k++) {
    const r=5/7+(2/7)*k/21;
    const diff=(dA*dA-dB*dB)/(2*R*r);
    assert(diff<(1-Math.cos(beta))*.85);
    const cA=(R*R+r*r-dA*dA)/(2*R*r),cB=(R*R+r*r-dB*dB)/(2*R*r);
    if(cA<=1&&cB<=1){
     assert(Math.acos(cA)-Math.acos(cB)<beta);
     coexist++;
    }
    samples++;
   }
  }
 }
}
assert(samples===787200&&coexist>0);
console.log({samples,coexist});
