// Exact diagnostics for contiguous sums; theorem cutoff is not effective here.
import assert from "node:assert/strict";
const cases=[[3n,4n,7n],[3n,4n,6n],[3n,5n,7n,13n],[4n,8n,16n,5n,25n],[3n,9n,27n,5n,25n,125n],[3n,4n,8n,16n,7n]];
function primitive(b) {
  for(let t=2n;t<=b;t++){
    let z=t;
    while(z<b)z*=t;
    if(z===b)return t;
  }
  throw Error("unreachable");
}
let ranges=0, endpointChecks=0, duplicateOnly=0, mixedValueEqualities=0, mixedClassEqualities=0, isolatedSingletons=0;
const witness=[];
for(const D of cases){
 const cap=D.reduce((a,b)=>a<b?a:b)**25n;
 const a=D.flatMap(b=>Array.from({length:25},(_,j)=>({b,e:BigInt(j+1),v:b**BigInt(j+1)}))).filter(x=>x.v<=cap).sort((x,y)=>x.v<y.v?-1:x.v>y.v?1:0);
 const cls=new Map(D.map(b=>[b,primitive(b)]));
 for(let i=1;i+1<a.length;i++){
   if(cls.get(a[i-1].b)!==cls.get(a[i].b)&&cls.get(a[i+1].b)!==cls.get(a[i].b)){
     assert(a[i-1].v<a[i].v&&a[i].v<a[i+1].v);
     isolatedSingletons++;
   }
 }
 for(let i=0;i<a.length;i++){
   let S=0n;
   const ends=new Map();
   for(let j=i;j<a.length;j++){
     const {b,e,v}=a[j];
     S+=v;
     if(ends.has(b)) assert(ends.get(b)[1]+1n===e);
     else ends.set(b,[e,e]);
     ends.get(b)[1]=e;
     const geometric=[...ends].reduce((t,[d,[p,q]])=>t+(d**(q+1n)-d**p)/(d-1n),0n);
     assert(S===geometric);
     endpointChecks+=ends.size;
     ranges++;
     if(S===2n*v){
       if(j===i+1&&a[i].v===v)duplicateOnly++;
       else {
         mixedValueEqualities++;
         if(new Set(a.slice(i,j+1).map(x=>cls.get(x.b))).size>1)mixedClassEqualities++;
         witness.push({D:D.map(String),first:String(a[i].v),last:String(v),length:j-i+1});
       }
     }
   }
 }
}
assert(duplicateOnly>0 && mixedValueEqualities>mixedClassEqualities && mixedClassEqualities>0 && isolatedSingletons>0);
console.log({ranges,endpointChecks,duplicateOnly,mixedValueEqualities,mixedClassEqualities,isolatedSingletons,witness:witness.slice(0,9)});
