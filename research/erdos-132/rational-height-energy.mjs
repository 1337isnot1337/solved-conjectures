import assert from "node:assert/strict";

// Erdős #132 partial: index-lattice spacing and the sum of inverse heights.
const gcd=(a,b)=>b?gcd(b,a%b):a;
let seed=13572643;
const rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
let primitive=0,windows=0;
for(let p=1;p<=41;p++)for(let t=1;t<=41;t++)if(gcd(p,t)===1){
  for(let a=1;a<=8;a++)for(let b=1;b<=8;b++){
    const g=gcd(a*p,b*t),x=b*t/g,y=a*p/g,H=Math.max(p,t);
    assert(a*b%g===0&&Math.max(x,y)*8>=H);
    primitive++;
    if(rnd(256)===0){
      const m=3+rnd(24),C=new Map();
      for(let i=0;i<m;i++)for(let j=0;j<m;j++){
        const v=a*p*i-b*t*j;
        C.set(v,(C.get(v)||0)+1);
      }
      assert(Math.max(...C.values())===1+Math.floor((m-1)/Math.max(x,y)));
      windows++;
    }
  }
}
let pivots=0;
for(let f=0;f<1500;f++){
  const L=4+rnd(201), R=[];
  for(let i=0;i<L;i++){const a=1+rnd(37),b=1+rnd(37),g=gcd(a,b);R.push([a/g,b/g]);}
  const counts=new Map();for(const [a,b] of R){const k=a+":"+b;counts.set(k,(counts.get(k)||0)+1);}
  const w=Math.max(...counts.values());
  for(const [a,b] of R){
    const S=R.reduce((s,[c,d])=>s+gcd(a*d,b*c)/Math.max(a*d,b*c),0);
    assert(S<=10*Math.sqrt(L*w));pivots++;
  }
}
console.log({primitive,windows,pivots});
