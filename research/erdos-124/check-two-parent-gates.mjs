// Exact diagnostic for the first-label gate identity; not a cofinite test.
import assert from "node:assert/strict";
const Ds=[[3n,4n,7n],[3n,4n,6n],[3n,5n,7n,13n],[4n,8n,16n,5n,25n],[3n,9n,27n,5n,25n,125n]];
let windows=0,relationChecks=0,exactRelations=0,parentChecks=0;
for(const D of Ds){
 const cap=D.reduce((a,b)=>a<b?a:b)**14n;
 const counts=new Map();
 for(const b of D)for(let q=b;q<=cap;q*=b)counts.set(q,(counts.get(q)||0)+1);
 const a=[...counts.keys()].sort((a,b)=>a<b?-1:1);
 let mass=0n;
 const r=new Map();
 for(const x of a){r.set(x,mass-x);mass+=BigInt(counts.get(x))*x;}
 for(let l=0;l<a.length;l++){
   const W=a.slice(l).filter(q=>q<2n*a[l]);
   if(W.length<2)continue;
   windows++;
   const cs=Array(W.length).fill(0n);
   function visit(i,sum){
     if(i<W.length){
       for(let n=-2n;n<=2n;n++){cs[i]=n;visit(i+1,sum+n);}
       return;
     }
     if(sum || cs.every(x=>x===0n))return;
     relationChecks++;
     let suffix=0n, val=0n, rhs=0n, has=false;
     for(let j=W.length-1;j>=0;j--){
       const beta=BigInt(counts.get(W[j]))*suffix-cs[j];
       has||=beta!==0n;
       rhs+=beta*W[j];
       val+=cs[j]*r.get(W[j]);
       suffix+=cs[j];
     }
     assert(has&&val===rhs);
     if(val===0n)exactRelations++;
   }
   visit(0,0n);
 }
 // Recheck the local parent identity and genuine-global status with initial
 // exponent 1, cutting the bitset at 4096. Only values below the gate
 // are used for parents, so later labels cannot fill them.
 const mask=(1n<<4097n)-1n;
 let prefix=1n;
 for(const x of a){
   if(x>2048n)break;
   const S=r.get(x)+x;
   const after=(prefix|(prefix<<x))&mask;
   for(let h=x;h<=S&&h<2n*x;h++){
     if(S-h>=x)continue;
     const u=h-x, v=S-h;
     const missing=(after>>h&1n)===0n;
     const missingParents=(prefix>>u&1n)===0n&&(prefix>>v&1n)===0n;
     assert(missing===missingParents);
     parentChecks++;
   }
   for(let i=0;i<counts.get(x);i++)prefix=(prefix|(prefix<<x))&mask;
 }
}
console.log({windows,relationChecks,exactRelations,parentChecks});
