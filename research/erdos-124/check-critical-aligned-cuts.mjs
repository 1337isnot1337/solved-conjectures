// Exact diagnostic only: classifies critical aligned tight cuts through 4096.
// The general finite-exception argument uses Matveev, not this bounded replay.
import assert from "node:assert/strict";
const gcd=(a,b)=>b?gcd(b,a%b):a;
const rat=(a,b)=>{const g=gcd(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>rat(a*d+b*c,b*d);
const zero=[0n,1n];
const p=(b,n)=>{let x=b;while(x<n)x*=b;return x;};
const survivors=[],out=[];
let visits=0;
for(let n=2;n<=4096;n++){
  const small=[];
  for(let b=3;b<=n;b++)if(p(b,n)-n<=b-1)small.push(b);
  let k=0;
  while((k+1)*(k+2)<=4*n-2)k++;
  const bound=small.reduce((s,b)=>add(s,[1n,BigInt(b-1)]),[BigInt(2*k+1),BigInt(2*n)]);
  if(bound[0]<bound[1])continue;
  survivors.push(n);
  const choices=[...small,...Array.from({length:n},(_,j)=>n+j+1)].filter(b=>b>=3);
  function verify(D,A,F){
    if(A[0]>A[1]||F[0]>F[1])return;
    if(A[0]===A[1]){
      if(F[0]===F[1]&&D.map(BigInt).reduce(gcd)===1n)out.push({n,D});
      return;
    }
    const z=A[1]-A[0];
    if(A[1]%z!==0n)return;
    const b=1n+A[1]/z;
    if(b<=BigInt(2*n))return;
    const q=add(F,[b-BigInt(n),b-1n]);
    if(q[0]===q[1]&&[...D.map(BigInt),b].reduce(gcd)===1n)out.push({n,D:[...D,Number(b)]});
  }
  function walk(i,D,A,F){
    visits++;
    if(A[0]>A[1]||F[0]>F[1])return;
    if(i===choices.length){verify(D,A,F);return;}
    const b=choices[i], q=BigInt(b-1);
    walk(i+1,D,A,F);
    walk(i+1,[...D,b],add(A,[1n,q]),add(F,[BigInt(p(b,n)-n),q]));
  }
  walk(0,[],zero,zero);
}
assert(JSON.stringify(survivors)==="[2,3,4,7,8,9,25]");
assert(JSON.stringify(out)==='[{"n":3,"D":[3,4,7]}]');
console.log({maxIntegerCut:4096,universalBoundSurvivors:survivors,enumerationNodes:visits,tight:out});
