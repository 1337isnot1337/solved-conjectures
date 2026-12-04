// Finite diagnostic for the exceptional-cut detection, not a safety certificate.
import assert from "node:assert/strict";
const families=[
 {D:[3n,5n,7n,13n], M:12n},
 {D:[3n,4n,7n], M:6n},
 {D:[3n,5n,9n,13n,25n], M:24n},
];
const next=(b,x)=>{let p=1n,k=0n;while(p<x){p*=b;k++;}return [p,k];};
let total=0, witnesses=0, farWitnesses=0;
for(const {D,M} of families){
 assert(D.reduce((s,b)=>s+M/(b-1n),0n)===M);
 const cuts=[...new Set(D.flatMap(b=>Array.from({length:160},(_,j)=>b**BigInt(j+1))))].sort((a,b)=>a<b?-1:1);
 const grid=cuts.map(x=>{const lookup=D.map(b=>next(b,x));return [x,lookup,lookup.reduce((s,[p],i)=>s+M/(D[i]-1n)*(p-x),0n)];});
 for(const [idx,d] of D.entries())for(let n=2n;n<=90n;n++){
    const y=d**n;
    const bi=D.findIndex(b=>b!==d);
    for(const [x,lookup,F] of grid){
      if(x<=y || x>1000n*y)continue; total++;
      if(2n*F>3n*M*y)continue;
      witnesses++;
      if(x>32n*y)farWitnesses++;
      const [[pd,k],[pb]]= [lookup[idx],lookup[bi]];
      const gap=pd>pb?pd-pb:pb-pd;
      assert(k>n && d**(k-n)*y===pd);
      assert(2n*gap<=3n*(d+D[bi]-2n)*y);
    }
 }
}
assert(farWitnesses>0);
console.log({finiteCuts:total,lowSurplusWitnesses:witnesses,farWitnesses});
