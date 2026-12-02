import assert from "node:assert/strict";

// Erdős #132 partial: regression for the extremal Laurent monomials
// and rational-circle distance comparisons. Not a conjecture verifier.
function permutations(a) {
  if (!a.length) return [[]];
  return a.flatMap((x,i) => permutations(a.filter((_,j)=>i!==j)).map(p=>[x,...p]));
}
const P=permutations([0,1,2,3,4]);
const sign=p=>p.flatMap((x,i)=>p.slice(i+1).filter(y=>y<x)).length%2 ? -1 : 1;
const terms=P.map(p=>[p,sign(p)]);
let seed=91437,checked=0;
function rnd(q){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%q;}
for(let test=0;test<20000;test++){
  const I=[0],J=[0];
  for(let row=1;row<5;row++){
    const small=1+rnd(37),large=small+1+rnd(37);
    I.push(I.at(-1)+(test%2?small:large));
    J.push(J.at(-1)+(test%2?large:small));
  }
  const M=I.map((x,i)=>[x,-x,J[i],-J[i],0]), coeff=new Map(), mult=new Map();
  for(const [p,s] of terms){
    const e=p.reduce((sum,c,r)=>sum+M[r][c],0);
    coeff.set(e,(coeff.get(e)||0)+s);
    mult.set(e,(mult.get(e)||0)+1);
  }
  const lo=Math.min(...mult.keys()),hi=Math.max(...mult.keys());
  assert(lo<hi && mult.get(lo)===1 && mult.get(hi)===1);
  assert(Math.abs(coeff.get(lo))===1 && Math.abs(coeff.get(hi))===1);
  assert(hi-lo<=2*(I.at(-1)+J.at(-1)));
  checked++;
}
// Rotation z=(Q^2-1+2Qi)/(Q^2+1); its trace is not integral.
const Q=211n, D=Q*Q+1n, Z=[Q*Q-1n,2n*Q], L=100, m=61;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const scale=(a,s)=>a.map(x=>x*s);
const pow=[[1n,0n]];for(let i=0;i<L;i++)pow.push(mul(pow.at(-1),Z));
const point=(pin,i)=>scale(mul(pin,pow[i]),D**BigInt(L-i));
const d2=([a,b],[c,d])=>(a-c)**2n+(b-d)**2n;
const norm=([a,b])=>a*a+b*b;
const steps=Array.from({length:m},(_,i)=>i);
const anchor=steps.map(i=>point([1n,0n],i));
const labels=(pts,p)=>new Set(pts.map(x=>d2(x,p)));
const intersect=(a,b)=>[...a].filter(x=>b.has(x));
const pins=[];
for(let x=-6n;x<=6n;x++)for(let y=-6n;y<=6n;y++)if(x||y)pins.push([x,y]);
const profiles=pins.map(p=>labels(anchor,point(p,0)));
let different=0,nonempty=0,maxOverlap=0;
for(let i=0;i<pins.length;i++)for(let j=i+1;j<pins.length;j++)if(norm(pins[i])!==norm(pins[j])){
  assert(profiles[i].size>=Math.ceil(m/2)&&profiles[j].size>=Math.ceil(m/2));
  const overlap=intersect(profiles[i],profiles[j]).length;
  maxOverlap=Math.max(maxOverlap,overlap);nonempty+=Number(overlap>0);
  assert(overlap<=132);different++;
}
assert(intersect(labels(anchor,point([2n,0n],0)),labels(anchor,point([1n,1n],0))).length>0);
const chord=new Set(anchor.slice(1).map(p=>d2(p,anchor[0])));
assert(chord.size===m-1);
let offPairs=0,offHits=0;
for(let i=0;i<25;i++)for(let j=i;j<25;j++){
  const p=pins[i],q=pins[j];if(norm(p)===1n&&norm(q)===1n)continue;
  // Signed index differences from -L to L with common denominator D^L.
  const ds=new Set();for(let k=0;k<=L;k++){ds.add(d2(point(p,k),point(q,0)));ds.add(d2(point(p,0),point(q,k)));}
  const hits=intersect(chord,ds).length;assert(hits<=132);offPairs++;offHits+=hits;
}
const reflected=anchor[0].map((v,i)=>2n*v-anchor[7][i]);
assert(d2(reflected,[0n,0n])!==norm(anchor[0]));
assert(chord.has(d2(reflected,anchor[0])));
console.log({checked,different,nonempty,maxOverlap,offPairs,offHits});
