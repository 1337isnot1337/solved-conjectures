import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), partial checkpoint.
Exact source: Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G,
Conjecture 4, with the diameter bound; https://www.erdosproblems.com/132.
General conjecture remains open; no claim about the divergence question.

Setup: a pin p sees every point at the runner-up distance 1 or diameter D.
Let A,B be its rings of radii 1,D; the global minimum is delta<1. All
bearings lie in an interval shorter than pi: the outer bearings are in
an arc of width pi/3 (all outer pair distances <=D), and every inner
bearing is within acos(1/(2D))<pi/2 of any fixed outer bearing; taking
the union with the outer arc still has width <pi. To see the outer-arc
claim, use one bearing as zero, unwrap all other bearings into
[-pi/3,pi/3], and apply the pairwise bound again to the endpoints.
Write beta=2 asin(delta/(2D)), alpha=2 asin(delta/2)>beta, and gamma
for the nonnegative cross angular gap giving delta. Here gamma=beta/2.

Directional lemma (also valid outside tangency). A distance d<1 has
within-ring angular gaps t_A,t_B and cross gap t_C. If each of
|t_A-t_C| and |t_B-t_C| is strictly below gamma, then m(d)<=|A|+|B|-1
whenever d occurs. In each angular direction at a site, there can be
at most one neighbor on each ring at d. If both neighbors existed on
that side their cross angular separation would be below gamma, giving
a distance below delta. Thus the d-graph has at most one edge in each
direction per vertex, hence is a union of paths (the least bearing in
a cycle would have two forward edges). Pin edges are absent.

Apply this lemma to d=f(3beta/2), where f(t)^2=1+D^2-2D cos(t).
Assume 0<beta<pi/15 and that this d occurs. Set c=cos(beta/2),
s=sin(beta/2). The tangency equation f(beta/2)=delta=2Ds gives
1/D=c-sqrt(3)s (the other root gives D<=1 for beta<pi/3).
Then d^2=4Ds^2(D+2c). It exceeds delta^2. On the outer ring its angular
gap is less than 2beta, since D(4c^2-1)>2c when beta<=pi/3 and D>1.
On the inner ring its gap is also below 2beta: the required inequality
D(D+2c)<4c^2 is equivalent to x^2-x-1>0 for x=2c/D; here
x=1+2cos(beta+pi/3)>1+2cos(2pi/5)=(1+sqrt(5))/2. This also gives
d<2sin(beta)<1. Both ring gaps are above beta, so both differ
from 3beta/2 by less than gamma. For example d occurs whenever an
inner midpoint of an outer delta-edge is in an outer delta-chain
of at least three sites: choose its adjacent third outer site.
This part does not require just one outer chain or restrict other sites.

One outer chain: complete at tangency gamma=beta/2, including
exterior inner bearings. If A is empty, delta has only outer edges. Let B have b sites, with angular
coordinates 0,beta,...,(b-1)beta. Any A inside its span must be at a
gap midpoint, by the minimum cross gap. No two consecutive midpoints
are occupied since alpha>beta. Hence a_i interior sites satisfy
2a_i<=b. For delta there are at most two exterior cross edges (one
per end). If a_i=0, m(delta)<= (b-1)+max(0,|A|-1)+2<=n for A nonempty.
For b=1 the same bound suffices. For b=2,3 and a_i>0, exactly one
midpoint is occupied. It lies in an end gap and blocks any exterior
delta contact at that end (the two inner bearings would differ by
beta<alpha). Thus there are at most three cross contacts in total;
together with the ring paths this gives m(delta)<=n.

If b>=4 and a_i>0, d=f(3beta/2) occurs. Its outer gap is strictly
between beta and 2beta, and beta<=pi/9 by the outer span, so d<D.
In fact d<1: writing u=beta/2<7/40,
1/D=cos(u)-sqrt(3)sin(u)>1-u^2/2-(7/4)u>2/3, hence
d^2<4*(3/2)*(7/40)^2*(7/2)<1. So d has no pin or B-B edges.
An exterior A has at most one d neighbor in B. The only possible
exterior A bearings on the left are -beta/2,-3beta/2, separated
by beta<alpha, so at most one is present; similarly on the right.
Each interior A contributes at most two d edges. Within A the
fixed forward gap graph is a union of paths, at most |A|-1 edges.
Thus m(d)<=|A|-1+2a_i+2<=n. This counting proof works also for beta>=pi/15 in the one-chain configuration.

Numerical checks below supplement the exact arguments. In particular
they reproduce a shortest-distance overload (not a counterexample to
the conjecture): seven B sites and three marked midpoints, plus pin.
*/
const f=(D,t)=>Math.hypot(D-1,2*Math.sqrt(D)*Math.sin(t/2));
const spec=(beta)=>{const D=1/(Math.cos(beta/2)-Math.sqrt(3)*Math.sin(beta/2));
return [D,2*D*Math.sin(beta/2),f(D,1.5*beta)];};
function counts(A,B,beta){
 const [D,delta,d]=spec(beta);
 const P=[[0,0],...A.map(t=>[Math.cos(t),Math.sin(t)]),...B.map(t=>[D*Math.cos(t),D*Math.sin(t)])];
 let lo=Infinity,hi=0,next=0,m0=0,m1=0;
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
  const q=Math.hypot(P[i][0]-P[j][0],P[i][1]-P[j][1]);
  lo=Math.min(lo,q);hi=Math.max(hi,q);if(q<D-1e-9)next=Math.max(next,q);
  m0+=+(Math.abs(q-delta)<1e-9);m1+=+(Math.abs(q-d)<1e-9);
 }
 return {lo,hi,next,m0,m1,n:P.length};
}
let checked=0;
for(let b=4;b<=10;b++){
 for(let j=1;j<=9;j++){
  const h=j/9*Math.PI/(3*(b-1)),[D,delta,d]=spec(h);
  const B=Array.from({length:b},(_,i)=>i*h);
  for(let mask=1;mask<1<<(b-1);mask++){
   if(mask&(mask<<1))continue;
   const Am=B.slice(1).flatMap((_,i)=>mask&(1<<i)?[(i+.5)*h]:[]);
   for(const l of [0,.5,1.5,2.5])for(const r of [0,.5,1.5,2.5]){
    const A=[...(l?[-l*h]:[]),...Am,...(r?[(b-1+r)*h]:[])];
    const C=counts(A,B,h);
    if(C.lo<delta-1e-9||C.hi>D+1e-9)continue;
    assert(d<1 && C.m1>0 && C.m1<=C.n);
    if(h<Math.PI/15-1e-9)assert(C.m1<=C.n-2);
    checked++;
   }
  }
 }
}
const h=Math.PI/22;
const example=counts([.5*h,2.5*h,4.5*h],Array.from({length:7},(_,i)=>i*h),h);
assert(example.n===11 && example.m0===12 && example.m1===5 && Math.abs(example.next-1)<1e-9);
console.log({checked,example});
