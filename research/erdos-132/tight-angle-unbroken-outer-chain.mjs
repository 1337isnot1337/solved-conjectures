import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conjecture 4.
https://www.erdosproblems.com/132. No claim of a general resolution.

Theorem. In the universal-pin setting, normalize second-largest
distance to 1 and let D>1 be the diameter. Pin p sees all other
sites at 1 or D; call their rings A,B. Assume the smallest distance
delta<1, and both rings are nonempty. Let alpha,beta be the same-ring
angular separations for delta and gamma the minimum cross angular
separation, with 0<2gamma<beta. If the outer B bearings form one
unbroken beta-chain, the conjecture holds, even at exact resonances.

Proof. As before bearings unwrap in length <pi, the outer span is
<=pi/3, and alpha>beta. If no cross delta edge exists, delta is rare
by the two ring path bounds. Otherwise, as 2gamma<beta<alpha, the
cross delta edges form a matching (two distinct neighbors on the other
ring would be 2gamma apart). Same-ring delta edges form disjoint paths
with at most a-1 and b-1 edges, where a=|A| and b=|B|. Thus m(delta)>n
implies at least four cross edges (since n=a+b+1), hence b>=4 and
some interior B has a cross delta contact. Use its adjacent B point
in the angular direction away from the matching A. This realizes
d=f(beta+gamma), where f(t)^2=1+D^2-2D cos(t).

Write s=sin(beta/2), c=cos(beta/2) so delta=2Ds. Now
d^2-delta^2=4D sin((beta+2gamma)/2) sin(beta/2)
 <8Ds^2 c,
by gamma<beta/2 and beta<=pi/9. Thus d^2<4Ds^2(D+2c).
The outer chord at 2beta has length 2Dsin(beta), with square
16D^2s^2c^2, bigger than d^2: indeed 4c^2-1>2>=2c/D.
As d>delta its outer chord angle is between beta and 2beta.
Since B is a beta-chain, d has no B-B occurrences.
Also D-1<=delta because f(gamma)=delta. Hence, with
s<=sin(pi/18)<7/40, we have D<=1/(1-2s)<20/13, so
d^2 < 4*(20/13)*(7/40)^2*(20/13+2) < 1.
In particular there are no pin edges.

Cross d-neighbors of an A point would be separated by
2(beta+gamma), strictly between 2beta and 3beta, so an A
point has at most one cross d-neighbor in the B chain. If b>=4,
the total number of cross d-edges is at most b. In fact the two
lists of potential A bearings are j*beta +/- (beta+gamma),
0<=j<b (up to translation); within a list, not even consecutive
indices can both occur, since alpha>beta. Thus at most
2ceil(b/2) in total. For b odd, equality would require both lists
to select exactly indices 0,2,...,b-1 (the unique max independent
set of an odd path). But the plus candidate at index 0 and the
minus candidate at index 2 would be only 2gamma<alpha apart.
So at most b for odd b>=3 too. No issue of counting a repeated
bearing: the two lists are disjoint since 2(beta+gamma)/beta is
strictly between 2 and 3. The within-A graph for d is a union of
paths at its fixed angular gap, so m(d)<=b+a-1=n-2, as required.

This proof does not extend unchanged to several B chains, since
there may be B-B edges of length d across breaks, and isolated B
sites can each have two d-neighbors. The calculation and sample
below exercise the previously unhandled equal-step resonance.
*/
const f=(D,t)=>Math.hypot(D-1,2*Math.sqrt(D)*Math.sin(t/2));
function resonance(beta) {
 // Bisection for alpha-beta=2gamma with f(gamma)=delta.
 const s=Math.sin(beta/2), q=D=>2*D*s;
 const gap=D=>Math.asin(Math.sqrt(Math.max(0,q(D)**2-(D-1)**2))/(2*Math.sqrt(D)))*2;
 let lo=1/(Math.cos(beta/2)-Math.sqrt(3)*s), hi=1/(1-2*s);
 for(let i=0;i<70;i++){
  const D=(lo+hi)/2;
  if(2*Math.asin(q(D)/2)-beta<2*gap(D))lo=D;else hi=D;
 }
 const D=(lo+hi)/2,delta=q(D),alpha=2*Math.asin(delta/2),gamma=(alpha-beta)/2;
 assert(2*gamma>0&&2*gamma<beta&&Math.abs(f(D,gamma)-delta)<1e-10);
 return [D,delta,alpha,gamma];
}
let samples=0;let example;
for(let i=1;i<=500;i++){
 const beta=i*.00013, [D,delta,alpha,gamma]=resonance(beta);
 const A=[0,3,6,9].flatMap(t=>[t*beta-gamma,(t+1)*beta+gamma]);
 const B=Array.from({length:11},(_,j)=>j*beta);
 const P=[[0,0],...A.map(t=>[Math.cos(t),Math.sin(t)]),...B.map(t=>[D*Math.cos(t),D*Math.sin(t)])];
 const d=f(D,beta+gamma);let shortest=0,alternate=0;
 for(let j=0;j<P.length;j++)for(let k=0;k<j;k++) {
  const r=Math.hypot(P[j][0]-P[k][0],P[j][1]-P[k][1]);
  assert(r>=delta-1e-9&&(r<=1+1e-9||Math.abs(r-D)<1e-9));
  shortest+=+(Math.abs(r-delta)<1e-9);
  alternate+=+(Math.abs(r-d)<1e-9);
 }
 assert(shortest===22 && P.length===20 && alternate>0 && alternate<=P.length-2);
 example={beta,alpha,gamma,n:P.length,shortest,alternate};
 samples++;
}
console.log({samples,example});
