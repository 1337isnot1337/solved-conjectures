import assert from "node:assert/strict";
// #132 exact checks: extremal offsets and singleton-fibre chord graph.
const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d];
const scale=([a,b],k)=>[a*k,b*k],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const norm=([a,b])=>a*a+b*b, dot=([a,b],[c,d])=>a*c+b*d;
let echecks=0,chordChecks=0,sector=0;
for(let i=-9;i<=9;i++)for(let j=-9;j<=9;j++)for(let k=-9;k<=9;k++)for(let l=-9;l<=9;l++){
 const d=[i,j],e=[k,l],L=norm(d);
 if(norm(e)>0){assert(Math.max(norm(add(d,e)),norm(sub(d,e)))>L);echecks++;}
 if(!L||norm(e)!==L||norm(sub(d,e))===0)continue;
 const inSector=2*dot(d,e)>=L;sector+=Number(inSector);
 for(let h=-9;h<=9;h++){
   // Doubled centers for common tails are (1+i*h) d, (1+i*h) e.
   // Endpoints and centers have both been multiplied by 2.
   const a=mul([1,h],d),b=mul([1,h],e);
   assert(Math.max(norm(sub(scale(e,2),a))-norm(a),norm(sub(scale(d,2),b))-norm(b))>0);
   // Common heads: use the centered positions (-1+i*h)*d, (-1+i*h)*e.
   const c=mul([-1,h],d),f=mul([-1,h],e);
   assert(Math.max(norm(sub(scale(e,-2),c))-norm(c),norm(sub(scale(d,-2),f))-norm(f))>0);
   chordChecks+=2;
 }
}
console.log({echecks,chordChecks,sector});
