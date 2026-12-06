// Finite diagnostic only: least CRT representatives in complete small prime bands.
// Each row exhausts all distinct tuples in its window. No asymptotic claim.
// Run: node probe_progression_crt.js
const L=36n;
const mod=(a,m)=>((a%m)+m)%m;
function inv(a,m){let b=m,x=1n,y=0n;while(b!==0n){const q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}if(a!==1n)throw new Error("not coprime");return mod(x,m);}
function isPrime(x){for(let i=2;i*i<=x;i++)if(x%i===0)return false;return x>=2;}
function probe(P,k,r=1){
 const primes=Array.from({length:P},(_,i)=>P+i).filter(isPrime);
 let best=null, arg=null, mass=0, sets=0,tuples=0,polynomial=0;
 const chosen=[],cut=BigInt(P)**BigInt(k), R0=BigInt(r);
 function comb(start){
  if(chosen.length===k){
   sets++;
   const pp=chosen.map(p=>BigInt(p)**2n),Q=pp.reduce((a,b)=>a*b,1n),R=L*Q;
   const b=pp.map(p=>{const s=Q/p;return inv(s%p,p)*L*s;});
   const c=inv(Q%L,L)*Q;
   const valid=new Array(k).fill(true),order=[];
   function perm(j,a){
    if(j===k){
     tuples++;mass+=1/Number(R);
     a=mod(a,R);
     if(a<=cut)polynomial++;
     if(best===null||a<best){best=a;arg=order.slice();}
     return;
    }
    for(let i=0;i<k;i++)if(valid[i]){
     valid[i]=false;order.push(chosen[i]);
     perm(j+1,a-R0*BigInt(j)*b[i]);order.pop();valid[i]=true;
    }
   }
   perm(0,c);
   return;
  }
  for(let i=start;i<=primes.length-(k-chosen.length);i++){chosen.push(primes[i]);comb(i+1);chosen.pop();}
 }
 comb(0);
 if(best!==null){
  if(best%L!==1n||arg.some((p,i)=>mod(best+BigInt(i)*R0*L,BigInt(p)**2n)!==0n))throw new Error("bad winner");
 }
 return {P,k,r,primeCount:primes.length,sets,tuples,min:best?.toString(),arg,
         belowPtoK:polynomial,expectedBelowPtoK:Number(cut)*mass,unitArcMin:Number(best)*mass};
}
const rows=[];
for(const [P,k] of [[20,3],[40,3],[80,3],[160,3],[320,3],[20,4],[40,4],[80,4],[160,4],[20,5],[40,5],[80,5]])rows.push(probe(P,k));
if(typeof text==="function")text(rows);else console.log(JSON.stringify(rows,null,2));
