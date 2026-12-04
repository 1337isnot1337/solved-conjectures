// Exact finite replay of the cluster parent identity.
import assert from "node:assert/strict";
const families=[[3n,4n,7n],[3n,4n,6n],[3n,5n,7n,13n],[3n,4n,5n,7n,11n]];
const cap=4096n,mask=(1n<<(cap+1n))-1n;
let clusters=0,oneLayerTargets=0,twoLayerTargets=0,missing=0,parentChecks=0,resonances=0;
for(const D of families)for(const s of [1n,2n,3n,4n]){
 const a=D.flatMap(b=>{const z=[];for(let p=b**s;p<=cap;p*=b)z.push(p);return z;})
          .sort((a,b)=>a<b?-1:a>b?1:0);
 let S=0n,P=1n;
 for(let j=0;j<a.length;j++){
   const x=a[j];
   if((j===0||a[j-1]<x)&&S<2n*x){
     const C=[...new Set(a.slice(j).filter(q=>10n*q<=11n*x))];
     if(C.length>=2){
       const delta=C.at(-1)-x,r=S-x;
       const layers=Array.from({length:C.length+1},()=>[]);
       for(let m=0;m<1<<C.length;m++){
         let v=0n,k=0;
         for(let q=0;q<C.length;q++)if(m>>q&1){v+=C[q];k++}
         layers[k].push(v);
       }
       let Q=P;
       for(const q of C)Q=(Q|(Q<<q))&mask;
       clusters++;
       for(let k=1;k<=C.length;k++)for(let t=BigInt(k)*delta;t<x;t++){
          const n=BigInt(k)*x+t;if(n>cap)break;
          const first=layers[k].map(v=>n-v);
          const second=layers[k-1].map(v=>S-n+v).filter(w=>w>=0n);
          assert([...first,...second].every(h=>0n<=h&&h<x));
          const parents=new Set([...first,...second]);
          const naiveMissing=(Q>>n&1n)===0n;
          const parentMissing=[...parents].every(h=>(P>>h&1n)===0n);
          assert(naiveMissing===parentMissing);
          if(naiveMissing)missing++;
          if(t<=r)twoLayerTargets++;else if(t>r+BigInt(k-1)*delta)oneLayerTargets++;
          if(second.some(w=>first.includes(w)))resonances++;
          parentChecks+=parents.size;
       }
     }
   }
   S+=x;P=(P|(P<<x))&mask;
 }
}
assert(oneLayerTargets>0&&twoLayerTargets>0&&missing>0&&resonances>0);
console.log({clusters,oneLayerTargets,twoLayerTargets,missing,parentChecks,resonances});
