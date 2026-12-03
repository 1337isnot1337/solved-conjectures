/*
Erdős dot 2 | Erdős #132 | PARTIAL: exact split-partition obstruction
Goal: every n>=5-point planar set has a positive subdiameter distance
whose multiplicity is at most n (Erdős–Pach / Erdős–Fishburn, Conj. 4).
Source: https://doi.org/10.1016/0166-218X(94)00046-G
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let K,Q be a split partition of the graph of the two longest distances
(U^1/2,L^1/2), with K a clique and Q independent. Let e be the count of
shorter-of-the-two pairs inside K, z the number of q in Q with no such
neighbor in K, and F the subset of Q with >=2 such neighbors. Then
m(U^1/2)-n = e-|K|-z + sum_{q in F}(deg_U(q)-1).
This file classifies the finite obstruction for |K|>=4, complementing
split-three-anchor-obstruction.mjs. It does NOT solve the remaining
shorter-distance or nonsplit cases.

Input classification: Perucca, Four points, two distances, Steps 1–4,
https://www.antonellaperucca.net/didactics/4points2distances.pdf
and Erdős–Fishburn, Maximum planar sets that determine k distances,
https://doi.org/10.1016/0012-365X(95)00153-N, Theorem 1 (only regular
pentagon on five, no six). Grayzel arXiv:2601.09102v2 uses Perucca's list
for a different problem, #659, not this multiplicity obstruction.

              e  eligible doubles  max compatible  maximal excess
square        4        4                  4               4
rhombus       5        0                  0               1
isosceles     4        0                  0               0
equil+center  3        0                  0              -1
kite          2        0                  0              -2
pentagon-1    3        5                  4               3
pentagon      5        5                  5               5

Exact eligibility and compatibility, not just the upper bounds:
* The square has the four inward equilateral tips, one per side.
* The pentagon has the five inward equilateral tips, one per side.
* The trapezoid has three consecutive inward equilateral tips. It also
  has two unit-circle intersections on the pair of endpoints of the
  long base: the deleted pentagon vertex, and its reflection in the
  long base. The only incompatible pair is the deleted vertex and
  its reflection. In units where the side is 1, their squared
  distance is 4-phi^2>1, where phi is the golden ratio.
* No triple or higher unit-neighbor site is eligible in any row.
Thus F must be a compatible subset of the listed sites; m(U^1/2)>n
iff |F|>z+|K|-e. For the other four shapes this disposes of all but
the rhombus with z=0, where every nonanchor must have one unit link.
A second exact test below finds no allowed mixed U,L circle intersection
for the rhombus. Thus its overfull pattern has a UNIQUE diameter pair.
The earlier unique-diameter reduction (https://github.com/1337isnot1337/solved-conjectures/commit/0cc7f9002be086ec403c5d2e3302ec9b764cf3b8) then
supplies a rare shorter distance and settles the rhombus partition.

Proof/certificate: Any site with two U-neighbors is one of the
intersections of two circles of squared radius U around an anchor
pair. For anchor pairs of pentagon diagonal type, use the known
common side-neighbor and reflect it in that diagonal; this enumerates
both intersections even when the neighbor is missing from K. For other
pairs use their midpoint and the perpendicular displacement by
sqrt(U/|p-q|^2-1/4)*(p-q). Remove coincident anchors, and discard
candidates with any anchor distance squared greater than U other than
L. Compatibility means pairwise squared distance strictly <U. Matrix
entries below are exact: use integer polynomials in sqrt(2), sqrt(3),
sqrt(5), sin(36 degrees), with rational coefficients. Reduction uses
sin(36)^2=(5-sqrt(5))/8. Mixed-radius intersections use the same chord calculation, but sign-test
A+B sqrt(k) by comparing squares when A and B have opposite signs.
A zero polynomial proves equality. For every
nonzero sign used, contain the polynomial in a rational interval that
excludes zero. No floating-point tolerance and no generic-position
assumptions.

Replay: node research/erdos-132/split-large-anchor-certificate.mjs
*/
import assert from "node:assert/strict";

function gcd(a,b) { a=a<0n?-a:a; while(b){[a,b]=[b,a%b];}return a<0n?-a:a; }
const zero=()=>Array(16).fill(0n);
function F(v,d=1n){
 if(d<0n){v=v.map(x=>-x);d=-d;}
 assert(d>0n);
 let g=v.reduce((g,x)=>gcd(g,x),d);
 return {v:v.map(x=>x/g),d:d/g};
}
function q(n,d=1){const v=zero();v[0]=BigInt(n);return F(v,BigInt(d));}
function root(i){const v=zero();v[i]=1n;return F(v);}
const add=(a,b)=>F(a.v.map((x,i)=>x*b.d+b.v[i]*a.d),a.d*b.d);
const neg=a=>F(a.v.map(x=>-x),a.d);
const sub=(a,b)=>add(a,neg(b));
function mul(a,b){
 const v=zero();
 for(let i=0;i<16;i++)if(a.v[i])for(let j=0;j<16;j++)if(b.v[j]){
  const t=i&j,k=i^j;
  const c=a.v[i]*b.v[j]*BigInt((t&1?2:1)*(t&2?3:1)*(t&4?5:1));
  if(t&8){v[k]+=5n*c;v[k^4]-=c*(k&4?5n:1n);}
  else v[k]+=8n*c;
 }
 return F(v,8n*a.d*b.d);
}
const sq=a=>mul(a,a), sc=(a,n,d)=>mul(a,q(n,d));
const r2=root(1),r3=root(2),r5=root(4),s36=root(8);
const magic=10n**40n;
function sqrtfloor(n){
 let l=0n,r=n+1n;while(r-l>1n){let m=(r+l)>>1n;if(m*m<=n)l=m;else r=m;}return l;
}
const isqrt=k=>{const x=sqrtfloor(k*magic*magic);return [x,x+1n];};
const rr=[isqrt(2n),isqrt(3n),isqrt(5n)];
rr.push([sqrtfloor((5n*magic-rr[2][1])*magic/8n),sqrtfloor((5n*magic-rr[2][0])*magic/8n)+1n]);
const intervals=Array.from({length:16},(_,i)=>{
 let l=1n,h=1n;
 for(let j=0;j<4;j++){l*=((i>>j)&1)?rr[j][0]:magic;h*=((i>>j)&1)?rr[j][1]:magic;}
 return [l,h];
});
function sign(a){
 if(a.v.every(x=>!x))return 0;
 let l=0n,h=0n;
 for(let i=0;i<16;i++){const x=a.v[i];l+=x*intervals[i][x<0n?1:0];h+=x*intervals[i][x<0n?0:1];}
 if(l>0n)return 1;if(h<0n)return -1;throw Error("unresolved sign");
}
const cmp=(a,b)=>sign(sub(a,b)), eq=(a,b)=>cmp(a,b)===0;
const vadd=(a,b)=>a.map((x,i)=>add(x,b[i])), vsub=(a,b)=>a.map((x,i)=>sub(x,b[i]));
const scale=(v,f)=>v.map(x=>mul(x,f)), mid=(a,b)=>scale(vadd(a,b),q(1,2));
const perp=([x,y])=>[neg(y),x], dot=(a,b)=>add(mul(a[0],b[0]),mul(a[1],b[1]));
const d2=(a,b)=>dot(vsub(a,b),vsub(a,b));
const pt=(a,b)=>[a,b].map(x=>typeof x==="number"?q(x):x);

const h=sc(r3,1,2), half=q(1,2), T=sc(mul(r2,add(r3,q(1))),1,2);
const co36=sc(add(q(1),r5),1,4), co72=sc(sub(r5,q(1)),1,4);
const si72=mul(sc(co36,2),s36);
// Counterclockwise regular pentagon on the unit circle.
const P=[pt(1,0),pt(co72,si72),pt(neg(co36),s36),pt(neg(co36),neg(s36)),pt(co72,neg(si72))];
const U=d2(P[0],P[1]), L=d2(P[0],P[2]);
const cases=[
 ["square", [pt(0,0),pt(1,0),pt(0,1),pt(1,1)],q(1),q(2),4,4,4],
 ["rhombus",[pt(neg(h),0),pt(h,0),pt(0,half),pt(0,neg(half))],q(1),q(3),5,0,0],
 ["isosceles",[pt(neg(half),0),pt(half,0),pt(0,h),pt(0,add(q(1),h))],q(1),sq(T),4,0,0],
 ["equilateral+center",[pt(0,0),pt(1,0),pt(neg(half),h),pt(neg(half),neg(h))],q(1),q(3),3,0,0],
 ["kite",[pt(sc(T,-1,2),0),pt(sc(T,1,2),0),pt(0,mul(sub(q(1),h),T)),pt(0,neg(mul(h,T)))],q(1),sq(T),2,0,0],
 ["pentagon-1",P.slice(0,4),U,L,3,5,4],
 ["pentagon",P,U,L,5,5,5],
];
// Sign of a+b*sqrt(k), with k>0. Only compare squares when signs oppose.
function radicalSign(a,b,k){
 const sa=sign(a),sb=sign(b);
 if(!sa||!sb||sa===sb)return sa||sb;
 return sa*sign(sub(sq(a),mul(sq(b),k)));
}
let intersections=0,mixedChecks=0;
for(const [name,K,u,l,e,poolCount,budget] of cases){
 const pool=[]; let count=0;const expected=[];
 const isPent=name.startsWith("pentagon");
 for(let i=0;i<K.length;i++)for(let j=i+1;j<K.length;j++){
  const a=K[i],b=K[j],v=vsub(b,a),d=d2(a,b),m=mid(a,b);
  const unit=eq(d,u);assert(unit||eq(d,l));
  let x,y;
  if(unit){
   count++;
   x=vadd(m,scale(perp(v),h)); y=vsub(m,scale(perp(v),h));
   if(isPent)expected.push(cmp(dot(x,x),dot(y,y))<0?x:y);
  }else if(isPent){
   const hits=P.filter(p=>eq(d2(p,a),u)&&eq(d2(p,b),u));assert(hits.length===1);
   x=hits[0]; // Reflection across ab is 2*projection - x.
   const invL=sc(sub(q(5),r5),1,10); // L=(5+sqrt(5))/2.
   assert(eq(mul(invL,d),q(1)));
   y=vsub(vadd(a,scale(v,sc(mul(dot(vsub(x,a),v),invL),2))),vsub(x,a));
   if(name==="pentagon-1"&&i===0&&j===3)expected.push(x,y);
  }else{
   const lambda=eq(l,q(2))?q(1,2):eq(l,q(3))?sc(r3,1,6):sc(sub(q(2),r3),1,2);
   assert(eq(mul(d,add(q(1,4),sq(lambda))),u));
   x=vadd(m,scale(perp(v),lambda)); y=vsub(m,scale(perp(v),lambda));
  }
  for(const p of [x,y]){
   intersections++;
   assert(eq(d2(p,a),u)&&eq(d2(p,b),u));
   const ds=K.map(c=>d2(c,p));
   if(ds.some(k=>!sign(k)||(cmp(k,u)>0&&!eq(k,l))))continue;
   assert(ds.filter(k=>eq(k,u)).length===2);
   if(!pool.some(k=>!sign(d2(k,p))))pool.push(p);
  }
 }
 assert(count===e && pool.length===poolCount);
 if(isPent)assert(expected.length===pool.length&&expected.every(x=>pool.some(y=>!sign(d2(x,y)))));
 let maximum=0,bad=[];
 for(let i=0;i<pool.length;i++)for(let j=i+1;j<pool.length;j++)if(cmp(d2(pool[i],pool[j]),u)>=0)bad.push([i,j]);
 if(name==="pentagon-1"){
  assert(bad.length===1);
  const pair=bad[0].map(i=>pool[i]);
  assert(eq(d2(...pair),sub(sc(u,4),l)));
  assert(pair.some(p=>!sign(d2(p,P[4]))));
  assert(pair.some(p=>!sign(d2(p,expected[2])))); // reflection in the long base
 }else assert(bad.length===0);
 for(let mask=0;mask<(1<<pool.length);mask++){
  if(bad.some(([i,j])=>(mask>>i&1)&&(mask>>j&1)))continue;
  maximum=Math.max(maximum,mask.toString(2).replaceAll("0","").length);
 }
 assert(maximum===budget);
 // Enumerate U from anchor a and L from a distinct anchor b.
 let eligibleMixed=0;
 const invU=isPent?sc(add(q(5),r5),1,10):q(1);
 const invL=isPent?sc(sub(q(5),r5),1,10):eq(l,q(2))?q(1,2):eq(l,q(3))?q(1,3):sub(q(2),r3);
 for(let i=0;i<K.length;i++)for(let j=0;j<K.length;j++)if(i!==j){
  const a=K[i],b=K[j],v=vsub(b,a),dv=d2(a,b);
  const inv=eq(dv,u)?invU:invL;
  assert(eq(mul(inv,dv),q(1)));
  const t=sc(add(q(1),mul(sub(u,l),inv)),1,2);
  const k=sub(mul(u,inv),sq(t));assert(sign(k)>0);
  const base=vadd(a,scale(v,t)), normal=perp(v);
  for(const direction of [-1,1]){
   mixedChecks++;
   function compare(c,target){
    const w=vsub(base,c);
    return radicalSign(sub(add(dot(w,w),mul(k,dv)),target),sc(dot(w,normal),2*direction),k);
   }
   assert(!compare(a,u)&&!compare(b,l));
   if(K.some(c=>!compare(c,q(0))||(compare(c,u)>0&&compare(c,l)!==0)))continue;
   eligibleMixed++;
   if(name==="pentagon-1")assert(!compare(P[4],q(0)));
  }
 }
 assert(eligibleMixed===(name==="equilateral+center"?6:name==="pentagon-1"?4:0));
 console.log(name+": e="+count+", candidates="+pool.length+", max="+maximum+", mixed entries="+eligibleMixed);
}
console.log(intersections+" equal-radius and "+mixedChecks+" mixed-radius exact intersections certified");
