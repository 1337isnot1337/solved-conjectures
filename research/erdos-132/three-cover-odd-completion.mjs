/*
Erdős dot 2 | #132 | PARTIAL: no two-unit three-cover obstruction
for diameter/runner-up <= sqrt(3), at any order.
Source: Erdős–Fishburn (1995), Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Theorem. If the two-longest-distance graph has a three-vertex cover
spanning two unit edges and a short third edge (unit = runner-up)
then some subdiameter length occurs at most n times, without
any upper bound on the diameter ratio. It does not establish
the full Erdős–Pach conjecture.

0. Large diameter. Let D>sqrt(3), and retain AC=BC=1, AB<1,
alpha=angle(ACB)/2 in (0,30). The two far unit-double sites
for AC,BC are inadmissible: their third length 2sin(30+alpha)
is strictly between 1 and sqrt(3)<D. The two near sites have
separation 2sin(60-alpha)>1 so cannot coexist in Q. The only
remaining candidate is the reflection R of C over AB, a double
on AB. Its third length 2cos(alpha)>sqrt(3) must equal D if
present. Its C-bearing is the downward bisector, making an
angle 60-alpha>alpha with either near tip's C-bearing,
so its distance from that tip is >1 by the law of cosines
(acos(D/2)=alpha). Hence at most one double site is possible,
no triple site, and the incidence count gives m(1)<=n.

1. Convex-core count for D<=sqrt(3). By 9446c7b, overfull unit multiplicity forces
every nonanchor to have a unit link, and all but at most two of
them are within the three unit disks. When there are fewer than
two exceptions, use a3c4ebc. With two, the core Y after deleting
them from the independent part is strictly convex by the disk
tangents, has size n-5, and realizes neither D nor 1. If everything
except the diameter were overfull, there would be at most
 B=floor((n(n-1)/2-2)/(n+1))-1
labels below 1 (at least two D pairs exist, and one label is the
runner-up). In BOTH parities B=floor((n-5)/2) for n>=11.
In particular, saving the runner-up label also closes the odd
case: by Altman and Fishburn (Theorems 1,2 of
https://doi.org/10.1016/0925-7721(94)00020-V), for n>=12 the
core is regular or regular minus one vertex (even order >=8).
Its radius is below 1 since its longest chord exceeds its radius
and every core distance is <1. Thus three unit circles can cover
at most six such points, contradictory since |Y|>=7.
The same parity improvement applies to a one-unit cover with
D<=sqrt(3) and exactly two outside sites for n>=12, even though
the separate n=11 argument below is specific to two unit edges.
For n<=10 use the small-order proof cited in a3c4ebc.

2. Order eleven. Use the notation of 9446c7b:
 A=(sin(-alpha),-cos(-alpha)), B reflected, C=(0,0).
For p(r,t)=(r sin(t),-r cos(t)), the mandatory sites in Q are
 U=p(1,60-alpha), F=p(1,60+alpha), X=p(D,60-2alpha),
where 0<alpha<15 degrees and D=2sin(30+alpha).
Under the B=3 short-label budget, the lengths
 a=|AB|=|UF|=|UX|=2sin(alpha),
 c=|BU|=2sin(30-alpha),
 d=|BX|, e=|FX|=D^2-1
must not all be different. In fact a<d<c, and e>a. Here is
a verification. Since D=cos(alpha)+sqrt(3)sin(alpha),
|UX|^2=1+D^2-2D cos(alpha)=a^2. Put
g=2D cos(60+2alpha)=2cos(3alpha)-D. The cosine subtraction
formula gives d^2-a^2=c*g. Also c-g=2a^2 cos(alpha), so
c^2-d^2=a^2(2c cos(alpha)-1)>0, because the factor is
2cos(60+2alpha)>0. Using
cos(3alpha)=(3D-D^3)/2 in |FX|^2 gives e^2=(D^2-1)^2.
Finally e>a because D-1=sin(alpha)*(sqrt(3)-tan(alpha/2))
and sqrt(3)-tan(alpha/2)>1. All four lengths are positive and
<1, using independence and the anchor relations. The only
collisions to check are e=d or e=c. The first occurs exactly
at alpha=10: e,d have squared lengths
1+D^2-2D cos(3alpha), 1+D^2-2D cos(60-3alpha).
For e=c the unique root, if present, is in [10.308,10.309]:
e increases strictly, c decreases strictly, and directed
intervals verify opposite signs at the endpoints.

3. Exact finite certificate for those two alpha ranges. The only
short labels available are now a,d,c. Any additional nonanchor
site other than U,F,X must be at one of these three distances
from U and F. Because U and F are distinct, the two-circle
intersection formula gives at most 18 labeled trial sites. For
every trial, test the necessary distances to A,B,C in {a,d,c,1}
(exclude diameter links for any additional site by 9446c7b) and
to X in {a,d,c}. All tests use directed rational intervals on
squared distances. The alpha=10 case has at most ONE surviving
trial; the other interval has NONE. Coincidences or ambiguity
are conservatively retained in the upper bound, not used as
rejections. Thus the set cannot have the five additional
sites required at order eleven.

Replay: node research/erdos-132/three-cover-odd-completion.mjs
*/
import assert from "node:assert/strict";
const M=10n**25n;
const fl=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y), ce=(x,y)=>-fl(-x,y);
const q=(n,d=1)=>[fl(BigInt(n)*M,BigInt(d)),ce(BigInt(n)*M,BigInt(d))];
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-b,-a], sub=(x,y)=>add(x,neg(y));
function mul([a,b],[c,d]){
 const ss=[a*c,a*d,b*c,b*d].sort((u,v)=>u<v?-1:u>v?1:0);
 return [fl(ss[0],M),ce(ss[3],M)];
}
const inv=([a,b])=>{assert(a>0n);return [fl(M*M,b),ce(M*M,a)];};
const pow2=([a,b])=>{
 const p=a*a,q=b*b,lo=a<=0n&&b>=0n?0n:p<q?p:q,hi=p>q?p:q;
 return [fl(lo,M),ce(hi,M)];
};
function sqrtfloor(t){let a=0n,b=t+1n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=t)a=m;else b=m;}return a;}
const sr=([a,b])=>{assert(b>=0n);return [sqrtfloor((a>=0n?a:0n)*M),sqrtfloor(b*M)+1n];};
const pi=[q(3141592653589793238n,10n**18n)[0],q(3141592653589793239n,10n**18n)[1]];
const degrees=x=>mul(x,mul(pi,q(1,180)));
function series(x,parity){
 let term=parity?x:q(1),sum=term,upper;
 for(let j=1;j<=15;j++){
  let i=2*j+parity;
  term=mul(mul(term,pow2(x)),q(1,i*(i-1)));
  sum=j%2?sub(sum,term):add(sum,term);
  if(j===14)upper=sum[1];
 }
 return [sum[0],upper];
}
const sin=x=>series(degrees(x),1),cos=x=>series(degrees(x),0);
const one=q(1),two=q(2),half=q(1,2);
const P=(r,t)=>[mul(r,sin(t)),neg(mul(r,cos(t)))];
const vadd=(a,b)=>a.map((x,i)=>add(x,b[i])), vsub=(a,b)=>a.map((x,i)=>sub(x,b[i]));
const sc=(a,t)=>a.map(x=>mul(x,t)), perp=([a,b])=>[neg(b),a];
const d2=(a,b)=>{const [x,y]=vsub(a,b);return add(pow2(x),pow2(y));};
const reflect=([x,y])=>[neg(x),y];
const cross=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
const guards=a=>{
 const D=mul(two,sin(add(q(30),a)));
 return sub(sub(pow2(D),one),mul(two,sin(sub(q(30),a))));
};
assert(guards(q(10308,1000))[1]<0n&&guards(q(10309,1000))[0]>0n);
function test(alpha,max){
 const B=P(one,alpha),A=reflect(B),C=[q(0),q(0)],
 U=P(one,sub(q(60),alpha)),F=P(one,add(q(60),alpha)),
 X=P(mul(two,sin(add(q(30),alpha))),sub(q(60),mul(two,alpha)));
 const a=d2(A,B),d=d2(B,X),c=d2(B,U),short=[a,d,c],long=[...short,one];
 const V=vsub(F,U),L=inv(a);
 let candidates=0;
 for(const r of short)for(const s of short){
  const t=mul(half,mul(add(sub(r,s),a),L));
  const h=sub(mul(r,L),pow2(t));if(h[1]<0n)continue;
  const foot=vadd(U,sc(V,t)),normal=sc(perp(V),sr(h));
  for(const sign of [1,-1]){
   const p=sign===1?vadd(foot,normal):vsub(foot,normal);
   if([A,B,C].every(y=>long.some(l=>cross(d2(p,y),l))) &&
         short.some(l=>cross(d2(p,X),l)))candidates++;
  }
 }
 assert(candidates<=max);
 return candidates;
}
const first=test(q(10),1), second=test([q(10308,1000)[0],q(10309,1000)[1]],0);
let budgets=0;
for(let n=11;n<=30000;n++){
 assert(Math.floor((n*(n-1)/2-2)/(n+1))-1===Math.floor((n-5)/2));
 budgets++;
}
console.log(budgets+" label budgets; possible extra sites in the two exceptional intervals: "+first+", "+second);
