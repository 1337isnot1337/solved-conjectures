import assert from "node:assert/strict";
// #132 long cubic wedges: exact height cap, reciprocal symmetry, reflection charging.
let heightChecks=0,reflectionChecks=0,algebraChecks=0,charged=0;
for(let d=1;d<=60;d++){
 const D=d*d;
 for(let a=1;4*a*a<=D;a++){
  for(let y=-d;y<=d;y++)for(let v=y+1;v<=d;v++){
   const L=a*a+y*y,M=a*a+v*v;
   if(2*L<=D||2*M<=D||Math.max(L,M,(y-v)**2)>D)continue;
   assert(y*v>0);const x=(v-y)**2;
   assert(x<D&&4*(D-x)**2>3*D*D);heightChecks++;
  }
 }
}
const conj=([a,b])=>[a,-b],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d];
const rev=p=>[...p].reverse().map(conj),scale=(p,s)=>p.map(a=>a*s);
const value=(p,t)=>[...p].reverse().reduce((a,b)=>add(mul(a,t),b),[0,0]);
for(let x=-7;x<=7;x++)for(let y=-7;y<=7;y++)for(let v=-7;v<=7;v++){
 const Q=[[x,y],[0,v],[-x,y]];
 assert(String(rev(Q))===String(Q.map(w=>scale(w,-1))));
 for(const t of [[1,0],[-1,0],[0,1],[0,-1]]) {
   const h=mul(value(Q,t),conj(t));assert(h[0]===0);algebraChecks++;
 }
}
let seed=132;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
for(let t=0;t<600;t++) {
 const P=new Map(), put=(x,y)=>P.set(x+","+y,[x,y]);
 // This includes centers on the axis and genuine reflected pairs off it.
 put(0,0);put(0,1);
 for(let i=0;i<18;i++){const x=1+rand(15),y=rand(21)-10;put(x,y);if(rand(2))put(-x,y);}
 const support=new Set();let e=0;
 for(const [x,y] of P.values()){
  if(x<=0||!P.has((-x)+","+y))continue;
  assert(!support.has(x+","+y)&&!support.has((-x)+","+y));
  support.add(x+","+y);support.add((-x)+","+y);e++;
 }
 assert(e<=Math.floor((P.size-2)/2));charged+=e;reflectionChecks++;
}
assert(heightChecks>0&&charged>0);
console.log({heightChecks,reflectionChecks,algebraChecks,charged});
