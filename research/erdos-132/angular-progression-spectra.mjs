// Erdős dot 2. Partial #132: exact regression for progression anchors.
// Run: node research/erdos-132/angular-progression-spectra.mjs
import assert from "node:assert/strict";
const numerators=(m,p)=>{
  const A=p*p-1n,B=2n*p,C=p*p+1n,L=C**BigInt(m-1);
  let X=1n,Y=0n,F=L;
  return Array.from({length:m},()=>{
    const cur=[X*F,Y*F];
    [X,Y]=[A*X-B*Y,B*X+A*Y];
    F/=C;
    return cur;
  });
};
let pinPairs=0, nonempty=0, maxOverlap=0;
for(let m=5;m<=35;m+=5){
  const p=BigInt(m),P=numerators(m,p),L=(p*p+1n)**BigInt(m-1);
  const pins=[];
  for(let x=-4n;x<=4n;x++)for(let y=-4n;y<=4n;y++){
    const r=x*x+y*y;
    if(r===0n)continue;
    const spectrum=new Set(P.map(([X,Y])=>(1n+r)*L-2n*(x*X+y*Y)));
    assert(spectrum.size>=Math.ceil(m/2));
    pins.push({r,spectrum});
  }
  for(let i=0;i<pins.length;i++)for(let j=i+1;j<pins.length;j++){
    const a=pins[i],b=pins[j];
    if(a.r===b.r)continue;
    const overlap=[...a.spectrum].filter(v=>b.spectrum.has(v)).length;
    // Diagnostic with a loose constant; not a numerical proof of the uniform bound.
    assert(overlap<=4*m**(2/3));
    if(overlap)nonempty++;
    maxOverlap=Math.max(maxOverlap,overlap);
    pinPairs++;
  }
}
let curvatureIdentities=0;
for(let a=1n;a<=9n;a++)for(let b=-10n;b<=10n;b++)for(let t=-10n;t<=10n;t++){
  const w=a*t+b;
  assert(t*(1n-w*w)-a*(1n-t*t)*w===-a*b*t*t+(1n-a*a-b*b)*t-a*b);
  curvatureIdentities++;
}
assert(pinPairs>10000 && nonempty>0 && curvatureIdentities===3969);
console.log({pinPairs,nonempty,maxOverlap,curvatureIdentities});
