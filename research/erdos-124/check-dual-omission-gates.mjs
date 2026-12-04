// Exact checks for dual gates and lower-half births, not cofinite coverage.
import assert from "node:assert/strict";
const families=[[3n,4n,7n],[3n,4n,6n],[3n,5n,7n,13n],[4n,8n,16n,5n,25n],[3n,9n,27n,5n,25n,125n]];
let cases=0,reflect=0,overlap=0,formalChecks=0,earlyRelations=0;
const cap=16384n,mask=(1n<<(cap+1n))-1n;
for(const D of families)for(const s of [1n,2n,3n]){
 const counts=new Map();
 for(const b of D)for(let a=b**s;a<=cap/3n;a*=b)counts.set(a,(counts.get(a)||0)+1);
 const values=[...counts.keys()].sort((a,b)=>a<b?-1:1);
 let S=0n,exists=1n;
 const P=new Map();
 for(const a of values){
   P.set(a,S);
   if(a<=S&&S<2n*a){
     const after=(exists|(exists<<a))&mask;
     for(let h=S/2n+1n;2n*h<=S+a;h++){
       cases++;
       if(after>>h&1n)continue;
       const v=S-h,u=h<a?h:h-a;
       assert(0n<=u&&u<a&&0n<=v&&v<a);
       assert((exists>>u&1n)===0n&&(exists>>v&1n)===0n);
       assert(u+v===(h<a?S:S-a));
       if(h<a)reflect++;else overlap++;
     }
   }
   for(let j=0;j<counts.get(a);j++){exists=(exists|(exists<<a))&mask;S+=a;}
 }
 for(const x of values){
   const W=values.filter(a=>x<=a&&a<2n*x);
   const vars=W.flatMap(a=>[[a,0],[a,1]]);
   for(let h=0;h<vars.length;h++)for(let i=h+1;i<vars.length;i++)
   for(let j=i+1;j<vars.length;j++)for(let k=j+1;k<vars.length;k++){
     const indices=[h,i,j,k];
     for(const signs of [[1n,1n,-1n,-1n],[1n,-1n,1n,-1n],[1n,-1n,-1n,1n]]){
       const A=new Map(indices.map((v,l)=>[v,signs[l]]));
       let lhs=0n,rhs=0n,suffix=0n,lead=0n;
       for(let n=W.length-1;n>=0;n--){
         const a=W[n],u=A.get(2*n)||0n,v=A.get(2*n+1)||0n;
         lhs+=u*P.get(a)+v*(P.get(a)-a);
         const d=BigInt(counts.get(a))*suffix-v;
         rhs+=d*a;
         if(u||v)lead=d;
         suffix+=u+v;
       }
       assert(suffix===0n&&lead!==0n&&lhs===rhs);
       if(lhs===0n)earlyRelations++;
       formalChecks++;
     }
   }
 }
}
console.log({lowerHalfTargets:cases,reflect,overlap,formalChecks,earlyRelations});
