/*
Erdős dot 2 | #132 | PARTIAL THEOREM: complete four-anchor trapezoid.
Primary statement: Erdős–Fishburn, Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Live entry: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let K be a four-vertex cover of the graph of the two longest
distances 1,D. If its six sides consist of three 1, two disjoint
D and one short edge, #132 holds with no restriction on the
number of exterior noncover sites or on n. This finishes the
residual family in 79a5247. It is not the full four-cover case
and does not solve the unrestricted conjecture.

1. Existing reductions and coordinates.
Use df999d1 if there is no exterior site. The only residual
branch of 79a5247 is odd n>=13, exactly one exterior unit-active
site P, and o+z=2, where o is the number of exterior sites and
z the number of unit-inactive interior sites. Thus besides P
there is one exception J (either in or outside the common anchor
unit disks W). The ordinary set Y of in-lens unit-active
noncover sites has n-6 points. With the notation of the two
earlier checkpoints set
  A=(0,0), B=(1,0), C=(1-s,h), E=(s,h), 0<s<1/2,
  h=sqrt(1-s^2), H=sqrt(3)/2, t=1-2s, k=sqrt(1-t^2/4),
  P=(1+s*t,h*t), D=sqrt(2-2*s).
Reflection lets us take P on the right. The corner L on the left
is excluded, while the other old corners U=(1/2,H),
R=(s/2+H*h,h/2-H*s), and T=(1/2,h-k) must be occupied, because
the in-lens incidence surplus is exactly 3 and these are the
only doubles compatible with P (shown next).
All pairs among Y,P,J are strictly short.

2. Clip W by the P disk.
Write W'=W intersect the closed unit disk at P. Reflection
around the line through A bisecting rays AB,AE exchanges B,E,
C,P, and U,R: e.g. the C bearing eta is sent to phi-eta,
in the notation of 79a5247. Thus PU=CR<1 and PR=CU<1.
On the E unit circle, EP has bearing -2asin(s) and ET
has bearing -acos(t/2). Their gap acos(t/2)-2asin(s)
strictly decreases from 60 to 30 degrees (differentiate
in radians, 1/k-2/h<0), so PT<1 as well. If PL<=1, P
would be in the dual lens of all four old corners. Part 3
of 79a5247 shows each arc opposite A has no interior
distance maximum from A, and on each incident arc the
maximum is at its other endpoint. No point in the interior
of that lens can maximize distance from A. Its only corner
at D from A is C. Since P is distinct and AP=D, PL>1.

The A and E arcs between retained endpoints are uncut: the
feasible angular segment cut by another equal-radius disk is
a minor arc and contains the shorter arc between any two of
its points. The P circle cuts each of the B and C arcs exactly
once since each runs from a retained corner to L (the angular
feasible interval is connected). Thus W' has five corners
R,U,F,G,T in positive boundary order. F is B/P unit-circle
intersection, G the C/P intersection; the other intersection
in each case has x>1 and is not in W. In terms of
q=sqrt(1-s^2*D^2)/D these corners are
  F=(1+s*t/2-k*h,h*t/2+k*s),
  G=(1-s^2-q*h,h*(1-s)-q*(1-s)).
These formulas are the midpoint plus inward perpendicular
offset; for the rejected G intersection x>1 follows from
1-s^2>=3/4 and q*h>=H^2/sqrt(2)>1/4. The reflection above
exchanges T,F and fixes G. The P arc FG has no actual
noncover points since all other Q sites are strictly short
to P. For the same reason both F and G are forbidden as sites.

3. Diameter and the small-s branch.
The original W has diameter w<1 by df999d1. On any unit
circle arc of W', the only possible interior maximum of
distance to a fixed other point is at distance at least 1
(the far radial direction). A constant distance is likewise
1, impossible here. Since W' is a compact convex intersection
with interior, a farthest pair must therefore use corners.
Set v=UT. Reflection gives RF=v. The remaining five distinct
comparison types UR, UF, UG, TF, TG are strictly less than v,
by the directed interval certificate below on 0<s<1/2.
Hence UT is the only diameter pair among actual points in
W' with P distances strictly <1. Also v=H+k-h>=2H-1>1/sqrt(2),
so v is larger than the circumradius of the four anchors
(1/sqrt(2*(1+s)), as in df999d1).

For s<=19/100 the certificate shows v<PT<1. Thus at least
one of the global short labels is missing in Y. In a
counterexample the short label count is <=floor((n-5)/2),
since K already supplies two diameters. Therefore Y (odd
size n-6>=7) attains the exact Altman minimum after removal of
that label. Altman classification (see
https://arxiv.org/html/2505.04283v5 §2.1) makes Y regular
odd with circumradius <1. It supplies at most eight unit
anchor contacts, and m(1)<=3+8+1=12, contradiction.

4. Large-s count.
On s>=19/100 all active-to-center contacts at length v from
Y to the five centers A,B,C,E,P number at most nine.
The interval certificate below proves this on the four
possibly occupied arcs R-U (A), U-F (B), G-T (C), and T-R (E).
For each arc about b and tested center a, squared distance
is an affine function of the dot product of b-a with the
unit radial direction. In a positively oriented minor
arc from u to w, an interior maximum direction x=b-a needs
u cross x>0 and x cross w>0, and an interior minimum needs
both signs reversed. Opposite strict endpoint signs give
at most one crossing; same strict signs with the relevant
extremum excluded give zero; absence of both extrema gives
monotonicity and at most one. The unconditional bound is two.
When joining the consecutive C and E arcs at T, if both
distances from P are strictly monotone in the same direction,
the entire concatenation supplies at most one contact. This
avoids double-charging a crossing sliding through T.
Checking at most nine contacts in the closed arcs is an upper
bound for the occupied sites; duplicate endpoints are harmless.

If J is inside W then it is also strictly inside the P disk
and contributes no additional internal v-pair in W'. It has
at most two contacts to K at v, since v exceeds the
circumradius of every anchor triple, and at most one to P.
If J is exterior, it has a D link to at least one anchor b.
The radius-v circle about J meets the unit b circle at two
points separated by angle >60 about b, if two exist: the
half-angle cosine (D^2+1-v^2)/(2D) is <sqrt(3)/2.
Indeed D<=sqrt(1.62) and v>=sqrt(3)-1; the expression
increases with D in this range for v<1 and decreases
with v, and at these rational-radical bounds is <0.82.
The active arc at b has angular width <60 (its endpoint
chord <=v<1 and it is a minor arc), giving at most one
contact to Y there, and the other three circles each give
at most two. Thus J has at most seven v-links to Y, in
addition to at most three to the five centers. K itself
has no v-pair: its only short edge t<=0.62<v.
Count m(v)<=1+9+7+3=20, settling odd n>=21, and if J
is in W the stronger 1+9+3=13 handles all n>=13.

5. Small odd orders in the exterior-exception case.
Among the fixed sites A,B,C,E,P,U,R,T there are at least
eight distinct short labels on s>=19/100, except possibly
in I=[1976/10000,1977/10000], where there are at least seven.
See the interval certificate. This rules out n=13,15,17
(short label budget <=6) and n=19 outside I (budget 7).
For n=19 in I, the certificate checks that no triple of the
five centers A,B,C,E,P has a circumcircle of radius v
(by the squared-side product minus 4*v^2 times squared
cross product). A collinear distinct triple also cannot
be equidistant from a site. Hence J has at most two
v-links to these five centers there, making m(v)<=19.
This completes the residual trapezoid.

Certificate design. Every numeric enclosure is directed
with a common integer denominator and exact square-root
bounds. Value intervals and first derivatives are carried
together. At s=1/2, exact zero checks for the contact sign
predicates use the displayed endpoint coordinates in
Q(sqrt(3)). Where a difference vanishes at that endpoint,
a strict derivative sign certifies the one-sided interval.
For small-order labels the nine representatives are
UT, PT, UR, CR, CE, RT, AT, CP, BR. The code counts
disjoint squared-length intervals on most subintervals.
Near the right endpoint it can instead verify decreasing
order UT,UR,CR,CP,PT,RT,AT,CE,BR. The comparisons it
omits are exact identities, writing w=s+sqrt(3)*h-1:
  UR^2-CR^2=2s*(1-w)>0,
  CR^2-CP^2=t*(1-w+t-t^2)>0,
  BR^2=1-w=t^2/(2-s+sqrt(3)*h)<t^2.
For the endpoint derivative tests, UT=UR=1 there, while
PT=RT=AT there since P=R=B and T lies on the bisector of AB.
For the diameter test UG=1 there too since G=A.
All tail labels are strictly between zero and one by the
coordinates and the geometric facts above (CP=2sD, whose
square equals (1-t)^2*(1+t)<1).
*/
import assert from "node:assert/strict";
const S=10n**24n, v=n=>[BigInt(n)*S,BigInt(n)*S];
const floor=(a,b)=>{assert(b>0n);return a>=0n?a/b:-((-a+b-1n)/b);};
const ceil=(a,b)=>-floor(-a,b);
const mn=a=>a.reduce((p,q)=>p<q?p:q),mx=a=>a.reduce((p,q)=>p>q?p:q);
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=a=>[-a[1],-a[0]],diff=(a,b)=>plus(a,minus(b));
const times=(a,b)=>{const z=a.flatMap(i=>b.map(j=>i*j));return [floor(mn(z),S),ceil(mx(z),S)];};
const recip=a=>{assert(a[0]>0n);return [floor(S*S,a[1]),ceil(S*S,a[0])];};
function root(a){assert(a>=0n);if(a<2n)return a;let x=a,y=(x+1n)/2n;while(y<x){x=y;y=(x+a/x)/2n;}return x;}
const rt=a=>[root(a[0]*S),root(a[1]*S)+1n];
const lift=i=>[v(i),v(0)];
const add=(a,b)=>[plus(a[0],b[0]),plus(a[1],b[1])],neg=a=>[minus(a[0]),minus(a[1])],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>[times(a[0],b[0]),plus(times(a[1],b[0]),times(a[0],b[1]))];
const inv=a=>{const x=recip(a[0]);return [x,minus(times(times(x,x),a[1]))];};
const div=(a,b)=>mul(a,inv(b)),sq=a=>mul(a,a);
const sqrt=a=>{const x=rt(a[0]);return [x,times(a[1],recip(times(v(2),x)))];};
const one=lift(1),two=lift(2),half=div(one,two),H=mul(half,sqrt(lift(3)));
const d2=(p,q)=>add(sq(sub(p[0],q[0])),sq(sub(p[1],q[1])));
function data(lo,hi){
 const s=[[lo,hi],v(1)],t=sub(one,mul(two,s)),h=sqrt(sub(one,sq(s)));
 const k=sqrt(sub(one,sq(mul(half,t)))),D=sqrt(sub(two,mul(two,s)));
 const U=[half,H],T=[half,sub(h,k)],R=[add(mul(half,s),mul(H,h)),sub(mul(half,h),mul(H,s))];
 const B=[one,lift(0)],C=[sub(one,s),h],E=[s,h],A=[lift(0),lift(0)],P=[add(one,mul(s,t)),mul(h,t)];
 const F=[sub(add(one,mul(half,mul(s,t))),mul(k,h)),add(mul(half,mul(h,t)),mul(k,s))];
 const m=div(sqrt(sub(one,sq(mul(s,D)))),D);
 const G=[sub(sub(one,sq(s)),mul(m,h)),sub(mul(h,sub(one,s)),mul(m,sub(one,s)))];
 return {A,B,C,E,P,U,R,T,F,G};
}

{
const names=["UR","UF","UG","TF","TG"];
let leaves=0,last=0,visited=0;
function prove(lo,hi){
 visited++;
 // dyadic subdivision before interval evaluation near the coarse domain
 if(hi-lo<=S/1024n){
  const p=data(lo,hi),v2=d2(p.U,p.T);
  const ok=names.every((name,j)=>{
    const f=sub(v2,d2(p[name[0]],p[name[1]]));
    return f[0][0]>0n || (hi===S/2n && (j===0||j===2) && f[1][1]<0n);
  });
  if(ok){leaves++;if(hi===S/2n)last++;return;}
 }
 assert(hi-lo>1n);
 const mid=(hi+lo)/2n; prove(lo,mid);prove(mid,hi);
}
prove(0n,S/2n);
console.log({leaves,last,visited});
}
{
const pairs=[["A","R","U"],["B","U","F"],["C","G","T"],["E","T","R"]];
const xy=(n,m=0)=>[BigInt(n),BigInt(m)]; // half units in Q(sqrt(3))
const e={A:[xy(0),xy(0)],B:[xy(2),xy(0)],C:[xy(1),xy(0,1)],E:[xy(1),xy(0,1)],P:[xy(2),xy(0)],U:[xy(1),xy(0,1)],T:[xy(1),xy(-2,1)],R:[xy(2),xy(0)],F:[xy(2,-1),xy(1)],G:[xy(0),xy(0)]};
const eadd=(a,b)=>[a[0]+b[0],a[1]+b[1]],esub=(a,b)=>[a[0]-b[0],a[1]-b[1]],emul=(a,b)=>[a[0]*b[0]+3n*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const evec=(a,b)=>e[a].map((x,i)=>esub(x,e[b][i]));
const vec=(p,a,b)=>p[a].map((x,i)=>sub(x,p[b][i]));
const cross=(a,b)=>sub(mul(a[0],b[1]),mul(a[1],b[0]));
const ecross=(a,b)=>esub(emul(a[0],b[1]),emul(a[1],b[0]));
const z2=(a,b)=>{let t=evec(a,b);return eadd(emul(t[0],t[0]),emul(t[1],t[1]));};
const zero=a=>a.every(x=>x===0n);
let leaves=0,last=0,min=S, maxTotal=0, seen=0,worst;
function tryit(lo,hi){
 const p=data(lo,hi),v2=d2(p.U,p.T);
 const sign=(x,ex)=>x[0][0]>0n?1:x[0][1]<0n?-1:hi===S/2n&&zero(ex)?x[1][0]>0n?-1:x[1][1]<0n?1:0:0;
 let total=0;
 for(const a of ["A","B","C","E","P"]){
 const rows=[];for(const [b,L,R] of pairs){
  if(a===b)continue;
  const f=sign(sub(d2(p[a],p[L]),v2),esub(z2(a,L),xy(4))),g=sign(sub(d2(p[a],p[R]),v2),esub(z2(a,R),xy(4)));
  
  const u=vec(p,L,b),w=vec(p,R,b),x=vec(p,b,a);
  const c=sign(cross(u,x),ecross(evec(L,b),evec(b,a))),d=sign(cross(x,w),ecross(evec(b,a),evec(R,b)));
  let noMax=c<0||d<0, noMin=c>0||d>0;
  const n=f*g<0?1:(f<0&&g<0&&noMax || f>0&&g>0&&noMin)?0:(noMax&&noMin)?1:2; 
  rows.push({b,n,mon:c*d<0?c:0});
 }
 if(a==="P") {const c=rows.find(x=>x.b==="C"),e=rows.find(x=>x.b==="E");if(c.mon&&c.mon===e.mon){total+=Math.min(c.n+e.n,1);c.n=e.n=0;}}
 total+=rows.reduce((x,y)=>x+y.n,0);
 {
 }
 }
 if(hi===S/2n)worst=total;
 return total;
}
function go(lo,hi){
seen++;
if(hi-lo<S/512n){
 const total=tryit(lo,hi);
 if(total<=9){leaves++;if(hi===S/2n)last++;maxTotal=Math.max(maxTotal,total);min=hi-lo<min?hi-lo:min;return;}
 if(hi-lo<1000000n)throw Error("could not certify "+lo+" "+hi+" bounds "+total);
}
const mid=(hi+lo)/2n;go(lo,mid);go(mid,hi);
}
go(S*19n/100n,S/2n);
console.log({leaves,last,maxTotal,seen,worst,min:String(min)});
}
{
const labels=["UT","PT","UR","CR","CE","RT","AT","CP","BR"];
const ord=["UT","UR","CR","CP","PT","RT","AT","CE","BR"];
let leaves=0,visited=0,tail=0,omit=0,special=0;
function low(lo,hi){
 if(hi-lo<=S/1024n){const p=data(lo,hi);if(sub(d2(p.P,p.T),d2(p.U,p.T))[0][0]>0n){omit++;return;}}
 assert(hi-lo>1n);const mid=(lo+hi)/2n;low(lo,mid);low(mid,hi);
}
function high(lo,hi){
 visited++;
 if(hi-lo<=S/1024n){
 const p=data(lo,hi),length=q=>d2(p[q[0]],p[q[1]]);
 let count=0,best=0n;
 for(let [l,r] of labels.map(q=>length(q)[0]).sort((a,b)=>a[1]<b[1]?-1:1))if(l>best&&r<S){best=r;count++;}
 if(count>=8){leaves++;return;}
 if(lo>=S*45n/100n){
 let ok=ord.slice(1).every((q,j)=>{
  const prev=ord[j];
  // Functions UR>CR, CR>CP and CE>BR follow the exact factorizations in the proof.
  if(["UR:CR","CR:CP","CE:BR"].includes(prev+":"+q))return true;
  const f=sub(length(prev),length(q));
  return f[0][0]>0n || (hi===S/2n && ["UT:UR","PT:RT","RT:AT"].includes(prev+":"+q)&&f[1][1]<0n);
 });
 if(ok){tail++;return;}
 }
 if(lo>=S*1976n/10000n && hi<=S*1977n/10000n && count>=7){special++;return;}
 if(hi-lo<10000000n)throw Error(lo+" "+hi+" "+count);
 }
 const m=(lo+hi)/2n;high(lo,m);high(m,hi);
}
low(0n,S*19n/100n);high(S*19n/100n,S/2n);
console.log({leaves,tail,omit,visited,special});
}
{
const p=data(S*1976n/10000n,S*1977n/10000n),N=["A","B","C","E","P"]; let tested=0;
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){
 let a=p[N[i]],b=p[N[j]],c=p[N[k]];
 let cr=sub(mul(sub(b[0],a[0]),sub(c[1],a[1])),mul(sub(b[1],a[1]),sub(c[0],a[0])));
 let test=sub(mul(mul(d2(a,b),d2(b,c)),d2(c,a)),mul(lift(4),mul(d2(p.U,p.T),sq(cr))));
 assert(test[0][0]>0n||test[0][1]<0n);tested++;
}
console.log(tested);
}
