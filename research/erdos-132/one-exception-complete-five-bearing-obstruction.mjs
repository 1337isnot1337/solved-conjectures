import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4;
https://www.erdosproblems.com/132.

This closes the one-exception theorem: a subdiameter distance
is rare whenever some pin sees all but at most one other site
at the diameter or the second-largest distance. It completes
9534561's continuous outer-tangency reduction, not general #132.
No new classification of all eleven- or twelve-site sets is claimed.

We use 9534561: in the only remaining case, n=11 or 12, both
rings A (radius 1) and B (radius D) have at most five sites and
at least one has five. The outer-tangency parameter beta lies in
[pi/15,pi/12), and all bearings unwrap into an interval of length
<pi. Write x=beta/2. Then
 D=1/(cos x-sqrt(3) sin x)=1/(2cos(pi/3+x)),
 delta=2D sin x, D^2=1+sqrt(3)delta+delta^2.
Here delta is the core minimum and the only remaining possibility
is that it stays the global minimum; otherwise the exceptional q
accounts for every new smallest pair.

If all subdiameter multiplicities exceed n, the number of labels
is at most five for n=11, and at most six for n=12, by pair counting.
At n=12 six labels force exactly one diameter pair
(66 minus five times 13), contrary to the five B sites all at
diameter from the pin. Thus at both orders there are at most five
labels. We show that a five-site ring in this setting cannot have
any site on the other ring.

Elementary five-bearing classification. Normalize the angular span
of the ring's five bearings to 1. The three interior bearings
and their complements (differences from the right endpoint)
all belong to the <=4 distinct positive gaps below 1. If their
union has size three, they are a,1/2,1-a with 0<a<1/2. The extra
differences 1/2-a and 1-2a are distinct and positive, so at least
one must already be in {a,1/2,1-a}. This gives a=1/4 or 1/3.
If the union has size four, the interior bearings have exactly
one complementary pair a,1-a and a third b (by the intersection
size and the only fixed point 1/2). Reflect to take a,b<1/2.
Now |a-b| is either a or b since it is below 1/2 and the only
candidate gaps there are a,b. Thus b=2a or a=2b.
For b=2a, 1-a-b=1-3a must be in {a,1-a,b,1-b};
this gives a=1/5 (a=1/4 would mean b=1/2, excluded).
For a=2b, 1-2a in that same set forces b=1/6 or 1/5;
b=1/6 fails the gap 1-a-b=1/2, leaving b=1/5.
So up to reflection and scale the templates are
  [0,1,2,3,4], [0,1,2,4,5], [0,1,2,3,5], [0,2,3,4,6].
Their gap sets are respectively 1..4, 1..5, 1..5, and {1,2,3,4,6}
times the angular step h. All have smallest gap h. Only the
first template has four gaps. Distances on each ring are strictly
increasing functions of absolute angular gap (<pi).

For any template its span label must be 1 or D, else there
are at least four labels on the ring plus both 1 and D outside.
If a five-gap template is used, all global labels occur on that
ring, including 1,D,delta. If delta does not occur on the ring,
it must instead be the four-gap template with BOTH 1 and D on it.

Case B has five sites. Its span is <=pi/3 and h>=beta.
The h*6 template is impossible. For either h*5 template we need
h=beta=pi/15 by the span and beta lower bound. For the four-gap
template with delta present, h=beta. A diameter span 4beta=pi/3
is excluded. A runner-up span requires 2Dsin(2beta)=1, whose
unique solution is beta=pi/15: 2sin(2beta) increases while 1/D
decreases, and equality holds at beta=pi/15 by the formula for D.
If delta is absent, the span is pi/3 and h=pi/12. The runner-up
gap is j*pi/12 for j<=3. Then D>=1/(2sin(pi/8)), which is
exactly D at beta=pi/12, outside the interval. Thus always
beta=pi/15, with integer-spaced bearings in units h=beta or,
equivalently, even-integer bearings in units x=beta/2. All five
global labels are l_j=2Dsin(jx), j=1..5 (l_4=1,l_5=D).

Case A has five sites and B does not. Its diameter angle
rho=2asin(D/2)<pi/2 (D<=1/(2sin(pi/8))<sqrt(2)).
With a five-gap template, the six-step template requires
rho>=6*pi/12=pi/2 since its runner-up gap is at most 4h;
impossible. In a five-step template the runner-up gap must
be 4h=pi/3 (j<=3 gives rho>=5pi/9); but rho=5pi/12 would
give D=2sin(5pi/24)<D(pi/15), also impossible.
Thus the four-gap template applies. If it realizes delta then
h=alpha=2asin(delta/2). The span cannot be D: the condition
D=2sin(2alpha) contradicts
  16delta^2(1-delta^2/2)^2(1-delta^2/4) < 1+sqrt(3)delta+delta^2.
To verify, delta<sin(pi/24)/sin(pi/8)<171/500 by its endpoint
value at beta=pi/12. The ratio of the left and right sides is
increasing for 0<delta<=171/500: its log derivative is
  2/delta - 2delta/(1-delta^2/2)
  - (delta/2)/(1-delta^2/4)
  - (sqrt(3)+2delta)/(1+sqrt(3)delta+delta^2)>0,
e.g. the first term is >5 and the terms subtracted are <1,1,3.
At 171/500 the inequality follows even with sqrt(3) replaced
by 1732/1000 on the right (exact check below).
Thus with delta present the span is 1 and h=pi/12, and all
labels are D and 2sin(jh/2), j=1..4, where
delta=2sin(h/2), D=sqrt(1+sqrt(3)delta+delta^2).
If delta is absent then span is D with runner-up gap jh=pi/3
for j<=3. Since rho=4h<pi/2, j=3 and h=pi/9. The five labels
are delta and 2sin(jh/2), j=1..4, where D=2sin(2h) and
delta=(sqrt(4D^2-1)-sqrt(3))/2.

FINAL ANGULAR OBSTRUCTION. On a five-site ring the bearings,
relative to any one of them as zero, are all integer multiples
of one unit (x in the B case, h in the A cases). For each label
l the admissible cross gap t_l satisfies
cos(t_l)=(1+D^2-l^2)/(2D). Each site on the opposite ring must
have a relative bearing representable as m*unit +/- t_l for
EACH of the five ring sites, with m distinct integers. Thus at
least five of the ten signed offsets +/-t_l/unit must have the
same residue modulo 1: a single signed offset fixes at most one
of the five bearing multiples once the other site's bearing is
specified. The intervals in the replay certify that this never
occurs. For the B case the offsets of integer residue come
only from t_1=x and t_5=11x (four signed offsets); the other
six signed offsets all have disjoint residues. For the two A
cases even allowing overlapping enclosures no five signed
offsets share a residue. We count signed offsets with duplicates
if necessary, so endpoint/rounding coincidences cannot invalidate
this exclusion. Hence neither five-ring can coexist with the
required other ring if there are at most five global labels.

All remaining one-exception cases are excluded. Together with
767b889, 663b1de, 9534561 and their earlier dependencies, this
proves the one-exception theorem stated above. It does not prove
that a general set has an almost-universal pin.

Replay is an exact rational interval certificate. The fixed-point
BigInt library rounds outwards at every operation; pi comes from
Machin's identity, and trigonometric remainders are bounded by the
first omitted alternating term. No floating point is used.
*/
const S=10n**30n;
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ceil=(a,b)=>-floor(-a,b);
const rat=(n,d=1)=>{const a=BigInt(n)*S,b=BigInt(d);return [floor(a,b),ceil(a,b)];};
const add=([a,b],[c,d])=>[a+c,b+d];
const neg=([a,b])=>[-b,-a];
const sub=(a,b)=>add(a,neg(b));
const min=a=>a.reduce((x,y)=>x<y?x:y);
const max=a=>a.reduce((x,y)=>x>y?x:y);
const mul=([a,b],[c,d])=>{const v=[a*c,a*d,b*c,b*d];return [floor(min(v),S),ceil(max(v),S)];};
const div=([a,b],[c,d])=>{assert(c>0n);const n=[a*S,b*S];return [min(n.flatMap(x=>[floor(x,c),floor(x,d)])),max(n.flatMap(x=>[ceil(x,c),ceil(x,d)]))];};
const sq=a=>mul(a,a);
const gt=(a,b)=>a[0]>b[1];
const isqrt=a=>{assert(a>=0n);if(a<2n)return a;let x=a+1n,y=(x+1n)/2n;while(y<x){x=y;y=(x+a/x)/2n;}return x;};
const sqrt=([a,b])=>[isqrt(a*S),isqrt(b*S)+1n];
const sym=t=>{const m=max([t[1],-t[0]]);return [-m,m];};
function atanInv(n){
 let z=rat(0),p=BigInt(n);
 for(let k=0;k<40;k++){const t=rat(1,BigInt(2*k+1)*p);z=add(z,k%2?neg(t):t);p*=BigInt(n*n);}
 return add(z,sym(rat(1,81n*p)));
}
const pi=sub(mul(rat(16),atanInv(5)),mul(rat(4),atanInv(239)));
const trig=(x,isSin)=>{
 let t=isSin?x:rat(1),z=rat(0),xx=sq(x);
 for(let k=0;k<18;k++){
  z=add(z,k%2?neg(t):t);
  t=div(mul(t,xx),rat((2*k+1+Number(isSin))*(2*k+2+Number(isSin))));
 }
 return add(z,sym(t));
};
const cos=x=>trig(x,false),sin=x=>trig(x,true);
const s3=sqrt(rat(3)),two=rat(2),one=rat(1),four=rat(4);
const twosin=x=>mul(two,sin(x));
const Dof=x=>div(one,sub(cos(x),mul(s3,sin(x))));
const D0=Dof(div(pi,rat(30))),D1=Dof(div(pi,rat(24)));
assert(gt(D0,twosin(mul(rat(5,24),pi)))&&gt(sqrt(two),D1));
assert(gt(rat(171,500),div(sin(div(pi,rat(24))),sin(div(pi,rat(8))))));
const z=rat(171,500), z2=sq(z);
const dbound=add(add(one,mul(rat(1732,1000),z)),z2);
const chordbound=mul(mul(rat(16),z2),mul(sq(sub(one,div(z2,two))),sub(one,div(z2,four))));
assert(gt(dbound,chordbound));

// Closed intervals in thousandths for offset ratios. For B use
// exact integer relations for the two integral offsets, to avoid
// artificial wraparound at residue 0 in the covering calculation.
const hB=div(pi,rat(30));
const cases=[{D:D0,h:hB,
 L:Array.from({length:5},(_,j)=>mul(D0,twosin(mul(rat(j+1),hB)))),
 bounds:[[1000,1000],[3963,3964],[6355,6356],[8678,8680],[11000,11000]],exact:[0,4]}];
const h1=div(pi,rat(12)),d1=twosin(div(h1,two)),
 D_A1=sqrt(add(add(one,mul(s3,d1)),sq(d1)));
cases.push({D:D_A1,h:h1,
 L:[...Array.from({length:4},(_,j)=>twosin(mul(rat(j+1,2),h1))),D_A1],
 bounds:[[405,406],[1601,1602],[2555,2556],[3462,3463],[4405,4406]],exact:[]});
const h2=div(pi,rat(9)),D_A2=twosin(mul(two,h2)),
 d2=div(sub(sqrt(sub(mul(four,sq(D_A2)),one)),s3),two);
cases.push({D:D_A2,h:h2,
 L:[d2,...Array.from({length:4},(_,j)=>twosin(mul(rat(j+1,2),h2)))],
 bounds:[[355,356],[499,501],[1590,1591],[2499,2501],[3355,3356]],exact:[]});
const result=[];
for(const {D,h,L,bounds,exact} of cases){
 const arcs=[];
 for(let i=0;i<5;i++){
  const [a,b]=bounds[i];
  if(!exact.includes(i)){
   const C=div(sub(add(one,sq(D)),sq(L[i])),mul(two,D));
   assert(gt(cos(mul(h,rat(a,1000))),C));
   assert(gt(C,cos(mul(h,rat(b,1000)))));
  }
  for(const sign of [-1,1]){
   const [u,v]=sign>0?[a,b]:[-b,-a];
   // Only the exact B integers touch a residue boundary, and
   // in that case their enclosures are the singleton {0}.
   const fu=Number(floor(BigInt(u),1000n)), fv=Number(floor(BigInt(v),1000n));
   assert(fu===fv);
   arcs.push([u-fu*1000,v-fv*1000]);
  }
 }
 const peak=Math.max(...arcs.flat().map(p=>arcs.filter(([u,v])=>u<=p&&p<=v).length));
 assert(peak<5);result.push(peak);
}
console.log({maxResidueOverlap:result});
