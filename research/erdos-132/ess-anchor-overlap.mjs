import assert from "node:assert/strict";

// Erdős #132 partial: supports and torsion fibres in the ESS overlap lemma.
const cross=[[1,0],[-1,0],[0,1],[0,-1]];
const sub=([a,b],[c,d])=>[a-c,b-d];
const det=([a,b],[c,d])=>a*d-b*c;
function partitions(xs){
  if(!xs.length)return [[]];
  const [x,...rest]=xs;
  return partitions(rest).flatMap(P=>[[[x],...P],...P.map((_,i)=>P.map((block,j)=>j===i?[x,...block]:block))]);
}
let admissible=0,rank2=0,diag=0;
const forms=new Map();
for(const support of [cross,[...cross,[0,0]]]){
  for(const P of partitions(support).filter(P=>P.every(B=>B.length>=2))){
    admissible++;
    const L=P.flatMap(B=>B.slice(1).map(x=>sub(x,B[0])));
    const pair=L.flatMap(a=>L.map(b=>[a,b])).find(([a,b])=>det(a,b)!==0);
    if(pair){rank2++;forms.set(JSON.stringify(pair),pair);continue;}
    assert(support.length===4 && P.length===2 && P.every(B=>B.length===2));
    assert(L.every(([a,b])=>Math.abs(a)===1&&Math.abs(b)===1));diag++;
  }
}
assert(admissible===15&&rank2===13&&diag===2);
let torsion=0,largestFibre=0;
for(const [[a,b],[c,d]] of forms.values())for(let n=2;n<=100;n++){
  const mult=new Map(), mod=x=>(x%n+n)%n;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const key=mod(a*i+b*j)*n+mod(c*i+d*j);
    mult.set(key,(mult.get(key)||0)+1);
  }
  for(const count of mult.values()){
    largestFibre=Math.max(count,largestFibre);
    assert(count<=Math.abs(a*d-b*c)**2);
  }
  torsion++;
}
console.log({admissible,rank2,diag,torsion,largestFibre});
