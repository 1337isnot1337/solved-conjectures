import assert from "node:assert/strict";
// #132: exact validation of balanced-line real continuation and extreme lift.
const A=([a,b],[c,d])=>[a+c,b+d], S=([a,b],[c,d])=>[a-c,b-d];
const M=([a,b],k)=>[a*k,b*k], N=([a,b])=>a*a+b*b;
const C=([a,b])=>[a,-b], T=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const E=(p,q)=>p.map((a,i)=>S(a,q[i]));
const zero=x=>N(x)===0;
const value=(p,t)=>A(M(p[0],t),p[1]); // only for the plane with constant=quadratic
const secondary=([a,b,c])=>A(M(a,2),c);
const sig=([a,b,c])=>[N(a)+N(b)+N(c),...A(T(b,C(a)),T(c,C(b))),...T(c,C(a))].join(",");
const inside=[ [1,0],[0,0],[4,0] ], middle=[[0,-2],[3,0],[0,-2]], reverse=[[0,-2],[-3,0],[0,-2]];
assert(sig(middle)===sig(reverse)&&sig(middle)===sig(inside));
assert(N(secondary(middle))===36&&N(secondary(reverse))===36&&N(secondary(inside))===36);
const zeroP=[[0,0],[0,0],[0,0]], A0=zeroP,B=[[0,0],[6,0],[0,0]],D=middle;
const X=[[-1,-1],[0,40],[-1,-1]],Y=X.map((p,i)=>A(p,inside[i]));
const fixture=[A0,B,D,X,Y];
let fcount=0;
for(let i=0;i<fixture.length;i++)for(let j=0;j<i;j++){
 const p=E(fixture[i],fixture[j]);
 assert(N(secondary(p))<=36);
 if(sig(p)===sig(middle))fcount++;
}
assert(fcount===3);
let checkedEdges=0, constEdges=0, sets=0, extremalEdges=0, continuedTies=0;
let seed=132;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
const grid=()=>[rnd(19)-9,rnd(19)-9];
function lex([a,b,c],[d,e,f]) {return (a-d)||(b-e)||(c-f)}
for(let t=0;t<1250;t++){
 const n=5+rnd(15), P=[];
 for(let i=0;i<n;i++){
   const a=grid(),b=grid(),h=i%3;
   const p=[a,b,A(a,[h,h*h])];if(!P.some(q=>String(q)===String(p)))P.push(p);
 }
 const edges=[];
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
   const p=E(P[i],P[j]);
   if(!zero(S(p[0],p[2])))continue;
   const [a,b]=p;
   edges.push({p,coef:[N(a),2*T(a,C(b))[0],N(b)],i,j});checkedEdges++;
   if(zero(a))constEdges++;
 }
 if(!edges.length)continue;
 edges.sort((a,b)=>lex(b.coef,a.coef));
 const x=2**16, L=edges[0], len=N(value(L.p,x));
 assert(edges.every(e=>N(value(e.p,x))<=len));
 assert(edges.every(e=>N(secondary(e.p))<=N(secondary(L.p))));
 const same=edges.filter(e=>sig(e.p)===sig(L.p));
 for(const e of same) {assert(N(value(e.p,x))===len);continuedTies++;}
 // Sum per-coset diameter counts, allowing the global maximum to be larger
 // than a particular coset's diameter.
 const Mx=new Map();
 for(const {p,i} of edges){
  const k=String(S(P[i][2],P[i][0]));
  const d=N(value(p,x));
  if(!Mx.has(k)||Mx.get(k)[0]<d)Mx.set(k,[d,1]);else if(Mx.get(k)[0]===d)Mx.get(k)[1]++;
 }
 const ct=new Map();
 for(const p of P){const k=String(S(p[2],p[0]));ct.set(k,(ct.get(k)||0)+1);}
 for(const [k,[d,c]] of Mx)if(d===len)assert(c<=ct.get(k));
 assert(same.length<=P.length);extremalEdges+=same.length;sets++;
}
console.log({checkedEdges,constEdges,sets,extremalEdges,continuedTies,fixtureLiftEdges:fcount});
