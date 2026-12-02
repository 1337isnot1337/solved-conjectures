import assert from "node:assert/strict";

// Erdős #132, partial: exact index-difference counts and ratio-neighbor
// bounds for common-center parity runs. Does not test ESS.
const gcd=(a,b)=>b?gcd(b,a%b):a;
const diffCount=(m,p,q)=>{
  const D=new Set();
  for(let i=0;i<m;i++)for(let j=0;j<m;j++)D.add(i*p-j*q);
  return D.size;
};
let diffChecks=0,minRatio=Infinity;
for(let m=2;m<=20;m++)for(let a=1;a<=24;a++)for(let b=1;b<=24;b++){
  const g=gcd(a,b),p=a/g,q=b/g, H=Math.max(p,q),d=diffCount(m,p,q);
  assert(d>=m*Math.min(m,H));
  const formula=m*m-Math.max(0,m-p)*Math.max(0,m-q);
  assert(d===formula);
  minRatio=Math.min(minRatio,d/(m*Math.min(m,H)));diffChecks++;
}
let ratioChecks=0;
for(let k=2;k<=29;k++){
  const rotations=[];for(let a=1;a<=k;a++)for(let b=1;b<=k;b++)if(gcd(a,b)===1)rotations.push([a,b]);
  for(const [a,b] of rotations){
    const counts=new Map();
    for(const [c,d] of rotations){
      const p=a*d,q=b*c,g=gcd(p,q),h=Math.max(p,q)/g;
      counts.set(h,(counts.get(h)||0)+1);
    }
    let partial=0;
    for(let H=1;H<=8;H++){partial+=counts.get(H)||0;assert(partial<=H*H);ratioChecks++;}
  }
}
console.log({diffChecks,minRatio,ratioChecks});
