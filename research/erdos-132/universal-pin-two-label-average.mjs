import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Exact source: Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G,
Conjecture 4; https://www.erdosproblems.com/132.

Result: the universal-pin case is settled. That is, if some point p
sees every other point at either the diameter D or the runner-up
distance (scaled to 1), a subdiameter distance occurs on at most n
pairs. No conclusion for general configurations or the divergence
question. This checkpoint closes the remaining tight-angle case,
including arbitrary chain breaks and all exact resonances.

Assume n>=5. The n=5 case is covered by Erdős–Fishburn 1995, and
for n>=6 the global minimum delta<1 by the planar two-distance
bound in Erdős–Fishburn 1996 (doi:10.1016/0012-365X(95)00153-N).
Write A,B for the two non-pin rings of radii 1,D, with a,b points.
If one ring is empty, or there is no cross edge at delta, its
multiplicity is at most a+b (each ring's distance graph has maximum
degree two); delta itself works. Otherwise let alpha,beta be the two
same-ring angular gaps for delta, and gamma the cross gap for delta,
so alpha>beta, all three nonnegative, and the pin has no delta edges.
Let f(t)^2=1+D^2-2D cos(t). Bearings unwrap into an interval of
length <pi: relative to any B bearing all B are within pi/3 and all
A within acos(1/(2D))<pi/2, by the diameter. Applying the diameter
bound to the B extrema then gives B span <=pi/3.

TIGHT ANGLES: 0<=2gamma<beta.
The cross minimum edges form a matching of size M (a double contact
would have the neighbors 2gamma apart; at gamma=0 they coincide).
The two same-ring graphs are unions of paths with fixed gap, with
c_A,c_B components inclusive of singleton sites. Thus
m(delta)=a+b-c_A-c_B+M. If m(delta)>n=a+b+1, then
M>=c_A+c_B+2. In particular b>=4. If b=4, necessarily M=4
and c_A=c_B=1. Any two consecutive B sites have matched A bearings
in the same order, separated by at most beta+2gamma<2beta<2alpha.
Because the A chain is unbroken, they must be separated by exactly
alpha. For gamma=0 that is impossible. For gamma>0 each such step
must go from A-minus-B offset -gamma to +gamma to increase the
length beyond beta; it cannot happen on two consecutive steps.
Thus an overfull minimum in this regime requires b>=5.

Therefore beta<=pi/12. Put s=sin(beta/2)<2/15, c=cos(beta/2),
u=sin(alpha/2)=Ds, v=cos(alpha/2), and note D-1<=delta=2Ds.
Then D<15/11, u<2/11, and c>=v. Consider the four candidate cross
gaps beta +/- gamma and alpha +/- gamma. Each is >gamma. The
largest resulting distance f(alpha+gamma), say dmax, satisfies
dmax^2-delta^2
 =4D sin(alpha/2+gamma) sin(alpha/2)
 <8D u^2 v,
since gamma<beta/2<alpha/2 and alpha<pi/3. Hence
dmax^2<4u^2*(1+2Dv)<4u^2*(41/11)<1. Further
1+2Dv<41/11<4*(1-4/121)<4v^2<=4c^2.
Consequently every candidate distance is strictly between delta
and the chord at TWICE the minimum gap on EACH ring. For A that
upper chord is 2sin(alpha) and for B it is 2Dsin(beta). So on each
ring a candidate's edges only join consecutive bearings.

Now two of the candidate distances with the SAME sign are realized:
at least one ring contains a matched vertex internal to its
shortest-chord path, since otherwise M<=2c_A and M<=2c_B, contrary
to M>c_A+c_B. Its two same-ring delta neighbors yield both signs
by pairing with its matched vertex on the other ring (at gamma=0
the two labels coincide). The other ring must have a matched vertex
with SOME same-ring delta neighbor, since otherwise all M matched
vertices there would be singleton components, also impossible.
Choose whichever sign it supplies. This gives realized and distinct
d_A=f(alpha +/- gamma) and d_B=f(beta +/- gamma), with a common sign.

Count these two distances together. Their same-ring edges collectively
number at most a+b-2, as each uses only consecutive pairs and the
labels differ. Across the rings their angular offsets differ by
alpha-beta<beta (indeed D<15/11<2c, so alpha<2beta).
Therefore from any vertex in either angular direction, there can be
at most one cross edge of the two labels combined. Two cross
neighbors in the same direction would be separated by less than
beta in angle, which is below either ring minimum. Total cross
edges <=2 min(a,b)<=a+b; neither label has pin edges as both <1.
The sum of the multiplicities is <=2(a+b)-2, so one positive
subdiameter multiplicity is <=a+b-1=n-2. No assumptions on the
resonance equation or the distribution of chain breaks were used.

LOOSE ANGLES: 2gamma>beta, 2gamma != alpha.
Cross delta edges are consecutive (any intervening site violates
the cross gap), and B-B delta edges are consecutive since
2gamma>beta. If 2gamma>alpha, the same holds for A-A. In the other
case beta<2gamma<alpha, we have alpha<2beta as follows. If beta>=pi/6,
delta<1 gives D<1/(2s)<=2c because 2sin(beta)>=1 (beta<pi/3).
If beta<pi/6, f(beta/2)<delta implies
(4c^2-3)D^2-2cD+1<0, so D<1/(c-sqrt(3)s)<2c, the last
inequality using 2c(c-sqrt(3)s)=1+2cos(beta+pi/3)>1.
In either case Ds<2cs=sin(beta), giving alpha<2beta.
Now an A-A edge can skip only one B, since skipping two would
require angular length >=2gamma+beta>2beta. Its skipped gaps
cannot both be cross delta contacts (that would force alpha=2gamma).
Charge each skipped A-A edge to a skipped gap with no delta edge;
charges are distinct because A-A shortest intervals are disjoint
except at endpoints. Thus m(delta)<=n-2.

TANGENCIES. 2gamma=alpha is covered by inner-tangency-all-chains.mjs
(commit c44c70b); 2gamma=beta is covered by
outer-tangency-broken-chains.mjs (e7cbc13) and its one-chain boundary
dependency outer-tangency-directional-slots.mjs (97e265d).
These exhaust the universal-pin cases. All branch checkpoints are
partial results toward the original conjecture.

The replay below exercises tight-angle both-chain breaks and
same-sign simultaneous counting. It is supplemental, not the proof.
*/
const f=(D,t)=>Math.hypot(D-1,2*Math.sqrt(D)*Math.sin(t/2));
function inspect(A,B,D,alpha,beta,gamma) {
 const P=[[0,0],...A.map(t=>[Math.cos(t),Math.sin(t)]),...B.map(t=>[D*Math.cos(t),D*Math.sin(t)])];
 const d=[f(D,gamma),f(D,alpha-gamma),f(D,beta-gamma),f(D,alpha+gamma),f(D,beta+gamma)];
 let count=[0,0,0,0,0],min=Infinity,hi=0,runner=0;
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
  const t=Math.hypot(P[i][0]-P[j][0],P[i][1]-P[j][1]);
  min=Math.min(min,t);hi=Math.max(hi,t);if(t<D-1e-9)runner=Math.max(runner,t);
  for(let k=0;k<d.length;k++)count[k]+=+(Math.abs(t-d[k])<1e-9);
 }
 return {n:P.length,count,min,hi,runner};
}
function resonance(beta,k){
 const s=Math.sin(beta/2);
 const g=D=>2*Math.asin(Math.sqrt(Math.max(0,4*D*D*s*s-(D-1)**2))/(2*Math.sqrt(D)));
 let lo=1/(Math.cos(beta/2)-Math.sqrt(3)*s),hi=1/(1-2*s);
 for(let j=0;j<65;j++){const D=(lo+hi)/2;if(k*(2*Math.asin(D*s)-beta)<2*g(D))lo=D;else hi=D;}
 const D=(hi+lo)/2,alpha=2*Math.asin(D*s),gamma=k*(alpha-beta)/2;
 assert(gamma>0&&2*gamma<beta&&Math.abs(g(D)-gamma)<1e-9);
 return [D,alpha,gamma];
}
let inequalities=0,overfull=0,example;
for(let j=1;j<=100;j++){
 const beta=j*Math.PI/1200,s=Math.sin(beta/2),
       D0=1/(Math.cos(beta/2)-Math.sqrt(3)*s),D1=1/(1-2*s);
 for(let i=0;i<=100;i++){
  const D=D0+(D1-D0)*i/100,delta=2*D*s,alpha=2*Math.asin(delta/2);
  const gamma=2*Math.asin(Math.sqrt(Math.max(0,delta*delta-(D-1)**2))/(2*Math.sqrt(D)));
  const top=f(D,alpha+gamma);
  assert(top<1 && top<2*Math.sin(alpha) && top<2*D*Math.sin(beta));
  inequalities++;
 }
}
for(let k=1;k<=3;k++)for(let j=1;j<=180;j++){
 const beta=j*.00012,[D,alpha,gamma]=resonance(beta,k);
 const stride=k+2, span=3*stride+k;
 const ai=[0,stride,2*stride,3*stride].flatMap(t=>Array.from({length:k+1},(_,i)=>t*beta-gamma+i*alpha));
 const bi=Array.from({length:span+1},(_,i)=>i*beta);
 const offset=(span+3)*beta;
 const A=[...ai,...ai.map(t=>t+offset)],B=[...bi,...bi.map(t=>t+offset)];
 const {n,count,min,hi,runner}=inspect(A,B,D,alpha,beta,gamma);
 if(Math.abs(min-f(D,gamma))>1e-9||hi>D+1e-9||Math.abs(runner-1)>1e-9)continue;
 if(count[0]<=n)continue;
 assert((count[1]>0&&count[2]>0&&count[1]+count[2]<=2*n-4)||
        (count[3]>0&&count[4]>0&&count[3]+count[4]<=2*n-4));
 overfull++;if(k===1)example={beta,n,count};
}
assert(overfull>0&&example);
console.log({inequalities,overfull,example});
