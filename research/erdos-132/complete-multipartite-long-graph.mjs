// Erdős dot 2 | #132 | partial theorem for complete multipartite cores.
// Exact named conjecture: https://www.erdosproblems.com/132 ; original
// Conjecture 4 in https://doi.org/10.1016/0166-218X(94)00046-G.
//
// Normalize the second-largest distance L to 1; write t=D^2>1 for
// the squared diameter. Suppose some core includes every L-edge and
// partitions into short classes (intra-class distances <1), with all
// cross distances exactly 1 or sqrt(t). No cap on the number of classes.
// Then for an ambient set of n>=5 points, m(L)<=n. This is not the
// full conjecture: many configurations do not admit this core partition.
//
// Corollary: also sufficient that every connected component of the
// long graph (edges of length L or D) is complete multipartite.
// Individual components contribute at most their size, except if a
// component consists of four singleton classes with five L-edges.
// Then the five unit edges form two equilateral triangles sharing
// an edge, so the sixth pair is D=sqrt(3)*L. Let o be its midpoint.
// Every outside point p is short to both endpoints, so the mean
// squared distance to them is |p-o|² + D²/4 < L². Thus all outside
// points are in the open radius-L/2 disk about o and contribute no
// long edges. The one overloaded component then contributes just
// five runner-up pairs, at most ambient n. This handles arbitrary
// inter-component layouts without claiming that arbitrary L-components
// with singleton classes can always be combined.
//
// Up to three classes: see the pseudoforest theorem, commit
// 935fbab25612b0326395fdb51e8c076701026f7a. With at least four classes,
// the certificate below proves there cannot be two points in one
// class: choose three pins in other classes, and compare the two
// points' exact squared distance as determined by the pin distances.
// Neither can be repeated, and their mutual distance cannot be <1.
//
// Here is completeness of the finite certificate. Choose four
// representatives, one of each of four classes. Their six squared
// distances have two labels. The determinant of twice the 3x3 Gram
// matrix about one representative must vanish. The enumerated factors
// show the only possible t>1 are 2, 3, (3+sqrt(5))/2, 2+sqrt(3).
// In particular t<4 and any three pins in different classes are
// noncollinear by strict triangle inequality: every side is <2 and
// at least 1. This also justifies avoiding divisions by a zero minor.
//
// For fixed pins 0,u,v with squared sides a,b,d, let H be twice the
// Gram matrix of u,v. A candidate with squared distances q0,q1,q2 to
// the pins has twice-dot-product vector h=(a+q0-q1,b+q0-q2).
// It exists exactly when h^T adj(H) h = 2 det(H) q0. The unique
// candidate's position is the vector with basis coefficients
// H^(-1)h. Squared distance between two such candidates is
// (h-h')^T adj(H) (h-h') / (2 det(H)). For any of the eight pin
// triangles, checking all eight distance labels thus covers every
// candidate for the fourth class, including degenerate positions.
// Compare every distinct pair of candidates. The certificate finds
// no squared distance below 1, proving all classes singleton.
// It also checks that at most one of the remaining candidates is
// cross-compatible with each fourth point. Whenever a fifth exists,
// the five-point two-distance set has exactly five distance-1 edges.
// Thus c=4 or 5. If c=4, m(L)<=5 since four equidistant sites are
// not planar; if c=5, m(L)=5. In either case ambient n>=5 suffices.
// The five-site conclusion also follows from the classical
// two-distance classification (Erdős–Fishburn, Maximum planar sets
// that determine k distances, Theorem 1). The no-short-extension
// check is the additional step here.
//
// All operations are exact small integer or quadratic-field operations.
import assert from "node:assert/strict";
const add=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0)+(q[i]??0));
const neg=p=>p.map(x=>-x),sub=(p,q)=>add(p,neg(q));
function mul(p,q){let r=Array(p.length+q.length-1).fill(0);p.forEach((x,i)=>q.forEach((y,j)=>r[i+j]+=x*y));return r}
const prod=(...a)=>a.reduce(mul,[1]),sum=(...a)=>a.reduce(add,[0]);
const scale=(p,k)=>p.map(x=>x*k);
const det3=(a,b,c,d,e,f)=>sum(prod(a,b,c),scale(prod(d,e,f),2),neg(prod(a,f,f)),neg(prod(b,e,e)),neg(prod(c,d,d)));
const T=[[1],[0,1]];
const pats=new Map();
for(let bits=0;bits<64;bits++){
const [a,b,c,d,e,f]=Array.from({length:6},(_,i)=>T[(bits>>i)&1]);
// a,b,c are squares to origin; d,e,f squares between the other points.
let p=det3(scale(a,2),scale(b,2),scale(c,2),sub(add(a,b),d),sub(add(a,c),e),sub(add(b,c),f));
while(p.length>1&&p.at(-1)===0)p.pop();
let gcd=(a,b)=>b?gcd(b,a%b):a;
let g=p.reduce((a,b)=>gcd(a,Math.abs(b)),0)||1;if(p.at(-1)<0)g=-g;
p=p.map(x=>x/g);
pats.set(p.join(","),(pats.get(p.join(","))??0)+1);
}
const signature=[...pats.entries()].sort().map(([p,k])=>p+":"+k).join(";");
assert(signature===""+["1:1","0,-3,1:6","1,-4,1:12","-1,3:4","0,0,-3,1:4","0,0,-2,1:3","1,-2,-2,1:12","0,1,-4,1:12","-1,2:3","0,-1,3:6","0,0,0,1:1"].sort().join(";"));

function certify(tInteger, B){
 const t=tInteger===0?[0,1]:[tInteger,0], one=[1,0], zero=[0,0];
 const same=(p,q)=>p[0]===q[0]&&p[1]===q[1];
 const M=([a,b],[c,d])=>[a*c-b*d,a*d+b*c+B*b*d];
 const S=(p,q)=>[p[0]+q[0],p[1]+q[1]], F=(p,q)=>[p[0]-q[0],p[1]-q[1]];
 const K=(n,p)=>[n*p[0],n*p[1]];
 function sign([a,b]){
  if(b===0)return Math.sign(a);
  assert(B===3||B===4);
  const x=2*a+B*b,y=b,Z=B*B-4;
  if(x===0||Math.sign(x)===Math.sign(y))return Math.sign(y);
  return Math.sign(x)*Math.sign(x*x-Z*y*y);
 }
 let basics=0,fifths=0,pairs=0;
 const vals=[one,t];
 for(const a of vals)for(const b of vals)for(const d of vals){
  const off=F(S(a,b),d);
  const det=F(K(4,M(a,b)),M(off,off));
  assert(sign(det)>0);
  const den=K(2,det), big=M(den,t);
  const Q=(x,y)=>S(F(K(2,M(b,M(x,x))),K(2,M(off,M(x,y)))),K(2,M(a,M(y,y))));
  const p=[];
  for(const q0 of vals)for(const q1 of vals)for(const q2 of vals){
   const x=F(S(a,q0),q1),y=F(S(b,q0),q2);
   if(same(Q(x,y),M(den,q0)))p.push({x,y,qs:[q0,q1,q2]});
  }
  basics+=p.length;
  for(let i=0;i<p.length;i++){
   let fifth=0;
   for(let j=0;j<p.length;j++)if(j!==i){
    const num=Q(F(p[i].x,p[j].x),F(p[i].y,p[j].y));
    assert(sign(F(num,den))>=0);
    if(i<j)pairs++;
    if(same(num,den)||same(num,big)){
     fifth++;
     const m=[a,b,d,...p[i].qs,...p[j].qs].filter(z=>same(z,one)).length+Number(same(num,den));
     assert(m===5);
    }
   }
   assert(fifth<=1);
   fifths+=fifth;
  }
 }
 return [basics,fifths,pairs];
}
const stats=[[2,0],[3,0],[0,3],[0,4]].map(args=>certify(...args));
assert(stats.map(x=>x[0]).join(",")==="3,10,12,24");
assert(stats.map(x=>x[1]).join(",")==="0,0,12,0");
console.log("64 Gram labels; exact candidate and extension counts: "+JSON.stringify(stats));
