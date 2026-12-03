// Erdős dot 2 | #132 | partial theorem for balanced join components.
// https://www.erdosproblems.com/132
//
// Let H be the graph of the two largest pair distances L<D. Each
// connected component may be EITHER complete multipartite (covered
// by commit 941f581af968562aad75c36892d09576468f75b4) OR a join of two
// triangle-free graphs each having an edge. "Join" means every pair
// across the two sides is in H. Then #132 holds, for every n>=5.
// This includes a new non-multipartite class. In particular, a
// connected cograph with clique number four and top-join factors of
// clique number at most two is covered: combine those factors into
// two sides of clique number two (partitions 2+2, 2+1+1, 1+1+1+1).
// Arbitrary cographs, e.g. unbalanced singleton joins, are not covered.
//
// Four-anchor rigidity, from 941f581: a K4 in H gives four possible
// squared ratios t=D²/L², and there is no fifth point that is short
// to exactly one anchor and long to the other three. For the latter,
// make the three long mates the pin triangle. The two points short
// to each other would be forbidden short extensions in that
// certificate. This forces each side of a balanced join to be a
// matching plus isolates: pick any edge in one side and an edge
// of the opposite side. No vertex on the first side can see exactly
// one endpoint of the first edge, by the K4 assertion, or both, by
// triangle-freeness. So the endpoints of every edge on each side
// have no further incident edge on that side.
//
// The rest is a finite, rigorous certificate. Each candidate is a
// two-circle intersection using the opposite anchor edge, and must
// be strictly short to both own-side anchors. In each anchor-edge
// frame place its two pins at (0,0),(sqrt(a),0), where a is their
// squared distance. Candidate slots have the form (x,s*sqrt(y))/(2sqrt(a)):
// x=a+q0-q1, y=4a*q0-x², with q0,q1 each in {1,t}. In-frame comparisons
// of squared distance to a level v reduce to the sign of a field element
// minus 2ss' sqrt(yy'), determined exactly by sign and squaring.
// For cross-frame slots, transform with the vector between the second
// anchor pair using outward-rounded rational intervals. A comparison
// that cannot exclude either L or D is retained, overcounting runner-up
// edges if necessary; there can be no false elimination.
//
// The certificate bounds the runner-up count by component size,
// except (a) the four-point, five-edge double triangle, and (b) a
// five-point, at-most-six-edge component containing a unit square.
// In (a) D=sqrt(3) and every outside vertex, short to both diameter
// endpoints, lies less than 1/2 from their midpoint by averaging squares.
// In (b) any outside vertex is short to all square corners. With
// origin at the center, its norm r obeys r²+|x|+|y|<1/2 and hence
// r²+r<1/2, giving r<(sqrt(3)-1)/2<1/2. In either case outside
// points have no L-edges. Thus the only potentially deficient ambient
// order is n=5 in (b). There is a short pair (an extra point and one
// own-side anchor), so if six runner-up pairs occur then the short
// distance has at most 4 copies. If there are <=5 runner-up pairs,
// the runner-up itself suffices. This completes the claimed case.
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
 let anchors=0,sets=0,heavy=0,max=0;
 for(const a of vals){
  const p=slots(a), O=[I(0),I(0)], X=[sqrtI(Fi(a)),I(0)];
  for(const P of p)for(const Q of p)for(const b of vals){
   if(rel(a,P,Q,b)!==0)continue;
   anchors++;
   const Pc=coords(P,a),Qc=coords(Q,a);
   const V=Qc.map((c,i)=>subI(c,Pc[i]));
   function orientation(W){
    const d=W.map((c,i)=>subI(c,Pc[i]));
    const s=subI(mulI(V[0],d[1]),mulI(V[1],d[0]));
    assert(s[0]>0n||s[1]<0n);
    return s[0]>0n?1:-1;
   }
   const eq=(v,w)=>sign(minus(v,w))===0;
   const opposite=(d,e,W)=>{
    const arr=slots(b).filter(p=>eq(p.b,d)&&eq(p.c,e)&&p.s===orientation(W));
    assert(arr.length===1);return arr[0];
   };
   const Oslot=opposite(P.b,Q.b,O), Xslot=opposite(P.c,Q.c,X);
   const A=cap(Oslot,Xslot,0,b), C=cap(P,Q,1,a);
   const transform=p=>{
    const r=mulI(I(p.s),sqrtI(Fi(p.y))), x=Fi(p.x), den=mulI(I(2),Fi(b));
    return [
     addI(Pc[0],divI(subI(mulI(x,V[0]),mulI(r,V[1])),den)),
     addI(Pc[1],divI(addI(mulI(x,V[1]),mulI(r,V[0])),den))
    ];
   };
   A.forEach(p=>{p.point=transform(p)});C.forEach(p=>{p.point=coords(p,a)});
   for(let aa=0;aa<1<<A.length;aa++)for(let cc=0;cc<1<<C.length;cc++){
    const S=[A.filter((_,i)=>aa>>i&1),C.filter((_,i)=>cc>>i&1)];
    const size=4+S[0].length+S[1].length;
    let m=[a,b,P.b,P.c,Q.b,Q.c].filter(x=>eq(x,one)).length;
    let bad=false;
    for(let side=0;side<2;side++){
     const l=side===0?b:a;
     for(const p of S[side]){
      // The two long pairs back to opposite anchors are exactly labeled.
      m+=Number(eq(p.b,one))+Number(eq(p.c,one));
      let deg=0;
      for(const q of S[side])if(p!==q){
       if(rel(l,p,q,one)>=0){
        if(rel(l,p,q,one)!==0&&rel(l,p,q,t)!==0)bad=true;
        if(++deg>1)bad=true;
       }
      }
     }
     for(let i=0;i<S[side].length;i++)for(let j=0;j<i;j++)m+=Number(rel(l,S[side][i],S[side][j],one)===0);
    }
    for(const u of S[0])for(const v of S[1]){
     const z=sqDistI(u.point,v.point);
     if(overlap(z,U))m++;
     else if(!overlap(z,T))bad=true;
    }
    if(bad)continue;
    sets++;max=Math.max(max,size);
    if(m>size){
     heavy++;
     if(size===4){assert(integer===3&&m===5);}
     else {
      assert(size===5&&m===6&&integer===2);
      const L=[a,P.b,Q.b,P.c,Q.c,b].map(x=>Number(eq(x,one)));
      const [i,j,k,l,m1,n]=L;
      assert([i+j+k,i+l+m1,j+l+n,k+m1+n].every(x=>x===2));
     }
    }
   }
  }
 }
 return {anchors,sets,heavy,max};
}
const stats=[[2,0],[3,0],[0,3],[0,4]].map(x=>check(...x));
assert(stats.map(o=>o.anchors).join(",")==="6,20,24,48");
assert(stats.map(o=>o.sets).join(",")==="30,36,72,48");
assert(stats.map(o=>o.heavy).join(",")==="8,12,0,0");
console.log("Exact/outward certificate: "+JSON.stringify(stats));
