// Exact finite checks of the aligned and perturbed inequalities, not a completeness test.
// Run: node research/erdos-124/check-aligned-reserve.mjs
import assert from "node:assert/strict";
const M=2520n, W=1n<<24n;
const U=[3n,4n,5n,6n,7n,8n,9n,10n];
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const next=(base,target,initial)=>{let w=initial;while(w<target)w*=base;return w;};
let families=0, integerCuts=0, perturbedCuts=0, equalityCuts=0;
for(let mask=1;mask<1<<U.length;mask++){
  const D=U.filter((_,i)=>mask>>i&1);
  const sigma=D.reduce((sum,b)=>sum+M/(b-1n),0n);
  if(sigma<M || D.reduce(gcd)!==1n)continue;
  for(let n=2n;n<=90n;n++){
    const F=D.reduce((sum,b)=>sum+(M/(b-1n))*next(b,n,1n),-M*n);
    assert(F>=sigma);
    if(sigma===M && F===M)equalityCuts++;
    integerCuts++;
  }
  if(sigma===M)continue;
  families++;
  const h=(2n*M)/(sigma-M)+4n;
  const etaNum=sigma-M< M/2n ? 2n*(sigma-M) : M; // eta=etaNum/(16*M)
  assert(h*(sigma-M)*16n>16n*M+2n*etaNum);
  // Choose delta=r/W smaller than all margins required in the proof.
  const r=(etaNum*W)/(64n*(sigma+2n*h*M));
  assert(r>0n && r*16n*(sigma+2n*h*M)<etaNum*W);
  for(let k=0;k<D.length;k++){
    const other=(k+1)%D.length;
    for(let t=0;t<4;t++){
      const scales=D.map((_,i)=>i===k?W:i===other?W-r/2n:W+BigInt((i+t)%4-2)*(r/4n));
      const cuts=new Set([W+1n,W+r,W+r+1n,h*W]);
      for(const [i,b] of D.entries()) for(let z=scales[i];z<=h*W;z*=b) if(z>W)cuts.add(z);
      for(const z of cuts){
        const F=D.reduce((sum,b,i)=>sum+(M/(b-1n))*next(b,z,scales[i]),-M*z);
        assert(16n*F>(16n*M+2n*etaNum)*W);
        perturbedCuts++;
      }
    }
  }
}
console.log({strictFamilies:families,integerCuts,perturbedCuts,criticalTightCuts:equalityCuts});
