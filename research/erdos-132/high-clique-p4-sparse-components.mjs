// Erdős dot 2 | #132 | clique-four/five P4-sparse components.
// https://www.erdosproblems.com/132
//
// The Erdős–Pach bound holds when the long graph H (the two largest
// lengths D,L) has P4-sparse components and its triangle-containing
// component has clique number at least four. This is not the general
// conjecture or the complete P4-sparse case. Use the Jamison–Olariu
// decomposition: a connected P4-sparse graph is a join unless it is
// a spider (https://www.sciencedirect.com/science/article/pii/0166218X9290036A).
// Spider components already covered by 596a89e; as in
// 506d754, a triangle forces all sites outside its H-component to be
// mutually short. Normalize L=1 throughout.
//
// CLIQUE FOUR. In a proper join, if the factor clique numbers are
// all <=2, they can be regrouped as the balanced 2+2 join already
// covered by 2652889. Otherwise the join is 3+1. The clique-one
// factor has a single site p (K4 short-extension obstruction in
// 941f581). In H-p the component T containing a triangle is unique
// and other sites are independent (half-lens lemma); each is a
// pendant at p. If T is decomposable as a join, its factors have
// sizes in clique number 1+1+1 or 2+1, and all its clique-one factors
// actually have one site by K4 rigidity. Then the core T+p is the
// balanced case, and the prior clique-four proof applies verbatim:
// its proof only needs this reduction and the pendants, not cograph
// structure. Otherwise T is a spider of clique number three.
//
// A thin k=3 spider then has empty head. A thick k=3 spider contradicts
// K4 rigidity, since a foot sees p and two of the three body pins.
// For k=2 the spider is thin, with independent nonempty head. The
// head is exactly one site: two head vertices would be short while
// both long to p and the two body pins. Thus in both cases the
// core consists of K4 (p plus a triangle in T), with two or three
// feet. Each foot is long to p and its one matched triangle vertex,
// short to the other two pins and to all other feet. We classify
// these slots by the certificate below. If the core overloads
// (m(L)>size of core), it is one of:
//   (i) a square and two feet, each unit from p and from its match,
//       with eight unit pairs on six sites;
//   (ii) four vertices of a regular pentagon and two feet, each
//       unit from p and from its match, with seven on six sites.
// All other cores plus pendants have nonoverloaded L-count.
//
// For (i), p is a square corner and each of its two unit square
// neighbors has a foot. Their bearings about p are 30 and 60
// degrees relative to the side through one unit neighbor (the
// exterior equilateral positions are not short to the other pins).
// Each pendant is short to both unit neighbors and therefore has
// radius 1 and angle in (30,60), by the square argument in 506d754.
// The chord delta=2sin(15 degrees) between the two feet is realized
// once within that arc. Of the three other corners, each unit
// neighbor has one delta contact at the opposite foot, and the
// diagonal neighbor has two delta contacts at the feet only:
// its squared distances are 3-2(sin(theta)+cos(theta)), strictly
// smaller in the open arc than at its ends. Thus exactly five
// in-component delta pairs. If two vertices are outside the
// component, their count absorbs the runner-up excess of two.
// If there is one outside vertex, it adds at most six delta pairs
// (two arc contacts and four to square corners). Hence n>=11 is
// covered; n<=10 uses the existing small-order theorem, Section 4.4:
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
//
// For (ii), at the golden-ratio diameter every four-anchor set
// extends to a regular pentagon (941f581's exact table: 12 of 12
// four-anchor assignments extend). The two feet match both of
// p's unit neighbors in the pentagon, so their inward bearings
// are +/-6 degrees. All pendants lie in the open arc between
// them, by the angular calculation in dc8a7c9. The chord between
// the feet occurs just once in the component: all other arc
// chords are smaller, and all cross distances to pentagon
// corners are larger (>= min(D-1,2sin(24 degrees))). Even one
// outside site absorbs the runner-up excess of one.
//
// CLIQUE FIVE. A decomposable component can be a join of factors
// all of clique number <=2, or a 3+2 regrouping, or 4+1. The first
// case is a K5 and the second was treated in 596a89e without any
// cograph assumption. In the 4+1 case the clique-one factor is a
// singleton p by K5 rigidity; in H-p the component T with K4
// leaves only independent pendants. If T decomposes as a join,
// all its small factors are cliques by the K5 obstruction; a 3+1
// split in T reduces with p to the preceding 3+2 core. The earlier
// clique-five proof dc8a7c9 applies. Otherwise T is a spider of
// clique number four. Each of its feet would see p and >=2 body
// pins if the spider is thick with k>=3, violating K5 rigidity.
// For a thin spider each foot is long only to p and its matched
// body pin among the K5. The pentagon slot lemma forces that match
// to be one of p's two unit pentagon neighbors, so k=2. The head
// has clique number two and no further vertices: any further head
// vertex sees both body pins and p, at least three long K5 edges.
// Thus the core is a pentagon and two feet (both unit to p and
// their match) and has nine L-pairs. As above the p-arc extremal
// chord occurs once in the component. Two outside sites absorb
// the runner-up excess of two; one adds at most 7 chord copies
// (five to pentagon vertices and two to the arc), so this chord
// occurs at most 8 times and n>=8 in that case.
//
// Exact/outward slot certificate for the clique-four spider core.
// Uses the same two-circle algebra and fixed-point interval engine
// as 2652889. Take anchors in all configurations at the four
// allowed diameter ratios from 941f581. Each foot is in an exact
// opposite-pin lens slot; cross-foot distances are screened by
// outward interval lower bounds, retaining uncertain candidates.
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


const scaleI=10n**20n;
const floorD=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ceilD=(a,b)=>-floorD(-a,b);
const addI=([a,b],[c,d])=>[a+c,b+d];
const negI=([a,b])=>[-b,-a];
const subI=(p,q)=>addI(p,negI(q));
const minI=a=>a.reduce((p,q)=>p<q?p:q);
const maxI=a=>a.reduce((p,q)=>p>q?p:q);
const mulI=([a,b],[c,d])=>{const z=[a*c,a*d,b*c,b*d];return [floorD(minI(z),scaleI),ceilD(maxI(z),scaleI)]};
const divI=([a,b],[c,d])=>{assert(c>0n);const z=[a,b].flatMap(x=>[c,d].map(y=>[x*scaleI,y]));return [minI(z.map(([x,y])=>floorD(x,y))),maxI(z.map(([x,y])=>ceilD(x,y)))]};
function root(n){assert(n>=0n);let a=0n,b=n+1n;while(b-a>1n){const h=(a+b)/2n;if(h*h<=n)a=h;else b=h;}return a;}
const sqrtI=([a,b])=>{assert(b>=0n);return[root((a>0n?a:0n)*scaleI),root(b*scaleI)+1n]};
const I=x=>[BigInt(x)*scaleI,BigInt(x)*scaleI];
const U=I(1), overlap=([a,b],[c,d])=>a<=d&&c<=b;
const sqDistI=(p,q)=>p.map((c,i)=>subI(c,q[i])).map(c=>mulI(c,c)).reduce(addI);
function check(integer,B){
 const t=integer?[integer,0]:[0,1], one=[1,0], vals=[one,t];
 const T=integer?I(integer):divI(addI(I(B),sqrtI(I(B*B-4))),I(2));
 const plus=([a,b],[c,d])=>[a+c,b+d], minus=([a,b],[c,d])=>[a-c,b-d];
 const k=(n,[a,b])=>[n*a,n*b], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c+B*b*d];
 const Fi=([a,b])=>addI(I(a),mulI(I(b),T));
 function sign([a,b]){
  if(!b)return Math.sign(a);
  const x=2*a+B*b, y=b;
  return !x||Math.sign(x)===Math.sign(y)?Math.sign(y):Math.sign(x)*Math.sign(x*x-(B*B-4)*y*y);
 }
 function mixsign(c,j,p){
  if(!j||!sign(p))return sign(c);
  const s=sign(c);
  if(s===0||s===Math.sign(j))return Math.sign(j);
  return s*sign(minus(mul(c,c),k(j*j,p)));
 }
 function slots(a){
  const out=[];
  for(const b of vals)for(const c of vals){
   const x=minus(plus(a,b),c), y=minus(k(4,mul(a,b)),mul(x,x));
   if(sign(y)<0)continue;
   for(const s of sign(y)?[-1,1]:[0])out.push({x,y,s,b,c});
  }
  return out;
 }
 function rel(a,p,q,z){
  const x=minus(p.x,q.x);
  const c=minus(plus(mul(x,x),plus(p.y,q.y)),k(4,mul(a,z)));
  return mixsign(c,-2*p.s*q.s,mul(p.y,q.y));
 }
 const coords=(p,a)=>[divI(Fi(p.x),mulI(I(2),sqrtI(Fi(a)))),divI(mulI(I(p.s),sqrtI(Fi(p.y))),mulI(I(2),sqrtI(Fi(a))))];
 function cap(p,q,side,a){
  return slots(a).filter(r=>rel(a,r,p,one)<0&&rel(a,r,q,one)<0).map(r=>({...r,side}));
 }

 let anchors=0,sets=0,heavy=0,maxFeet=0;
 for(const a of vals){
  const p=slots(a), O=[I(0),I(0)], O1=[sqrtI(Fi(a)),I(0)];
  for(const P of p)for(const Q of p)for(const b of vals){
   if(rel(a,P,Q,b)!==0)continue;
   anchors++;
   const W=[O1,coords(P,a),coords(Q,a)];
   const R=[a,P.b,Q.b],d=[[null,P.c,Q.c],[P.c,null,b],[Q.c,b,null]];
   const eq=(p,q)=>sign(minus(p,q))===0;
   const C=W.map((V,i)=>{
    const opposite=j=>{
     const Z=W[j],s=subI(mulI(V[0],Z[1]),mulI(V[1],Z[0]));
     assert(s[0]>0n||s[1]<0n);
     const arr=slots(R[i]).filter(p=>eq(p.b,R[j])&&eq(p.c,d[i][j])&&p.s===(s[0]>0n?1:-1));
     assert(arr.length===1);return arr[0];
    };
    const [A,B]=[0,1,2].filter(j=>j!==i).map(opposite);
    return slots(R[i]).filter(p=>rel(R[i],p,A,one)<0&&rel(R[i],p,B,one)<0).map(p=>{
     const r=mulI(I(p.s),sqrtI(Fi(p.y))), x=Fi(p.x), den=mulI(I(2),Fi(R[i]));
     return {...p,point:[
      divI(subI(mulI(x,V[0]),mulI(r,V[1])),den),
      divI(addI(mulI(x,V[1]),mulI(r,V[0])),den)
     ]};
    });
   });
   const L=[a,P.b,Q.b,P.c,Q.c,b].map(x=>Number(eq(x,one)));
   for(const X of [null,...C[0]])for(const Y of [null,...C[1]])for(const Z of [null,...C[2]]){
    const V=[X,Y,Z].filter(Boolean);
    if(V.length<2)continue;
    if(V.some((p,i)=>V.slice(0,i).some(q=>sqDistI(p.point,q.point)[0]>=U[1])))continue;
    sets++;maxFeet=Math.max(maxFeet,V.length);
    const m=L.reduce((a,b)=>a+b)+V.reduce((s,p)=>s+Number(eq(p.b,one))+Number(eq(p.c,one)),0);
    if(m>4+V.length){
     heavy++;
     assert(V.length===2&&V.every(p=>eq(p.b,one)&&eq(p.c,one)));
     if(integer===2){
      assert(m===8);
      const [i,j,k,l,m1,n]=L;
      assert([i+j+k,i+l+m1,j+l+n,k+m1+n].every(x=>x===2));
     }else assert(integer===0&&B===3&&m===7);
    }
   }
  }
 }
 return {anchors,sets,heavy,maxFeet};
}
const stats=[[2,0],[3,0],[0,3],[0,4]].map(x=>check(...x));
assert(stats.map(o=>o.anchors).join(",")==="6,20,24,48");
assert(stats.map(o=>o.heavy).join(",")==="6,0,24,0");
console.log("Exact/outward certificate: "+JSON.stringify(stats));
