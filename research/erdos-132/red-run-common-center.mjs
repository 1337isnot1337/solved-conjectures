// Erdős dot 2. Partial #132 exact angular-difference bookkeeping and numerical orbit diagnostics.
// Run: node research/erdos-132/red-run-common-center.mjs
import assert from "node:assert/strict";
const gcd=(a,b)=>b?gcd(b,a%b):a;
let differenceCases=0;
for(let p=1;p<=19;p++)for(let q=1;q<=19;q++){
  if(gcd(p,q)!==1)continue;
  for(let m=1;m<=16;m++)for(let l=1;l<=16;l++){
    const values=new Set();
    for(let i=0;i<m;i++)for(let j=0;j<l;j++)values.add(i*p-j*q);
    assert(values.size>=Math.min(m,q)*l);
    assert(values.size>=Math.min(l,p)*m);
    differenceCases++;
  }
}
const polar=(r,t)=>[r*Math.cos(t),r*Math.sin(t)];
const norm=([x,y])=>Math.hypot(x,y);
const add=([x,y],[a,b])=>[x+a,y+b];
const sub=([x,y],[a,b])=>[x-a,y-b];
const close=(x,y)=>assert(Math.abs(x-y)<1e-10);
let orbits=0;
for(let i=1;i<=40;i++)for(let j=1;j<=40;j++){
  const a=i/400,b=j/400,t=a+b;
  const R=Math.sin(a/2)/Math.sin(t/2),S=Math.sin(b/2)/Math.sin(t/2);
  const points=[[0,0]];
  let phi=0;
  for(let k=0;k<10;k++){
    points.push(add(points.at(-1),polar(1,phi)));
    phi+=Math.PI-(k%2===0?a:b);
  }
  const center=polar(R,b/2);
  const r=norm(points[3]);
  for(let k=0;k<points.length;k++){
    close(norm(sub(points[k],center)),k%2===0?R:S);
    if(k+3<points.length)close(norm(sub(points[k],points[k+3])),r);
  }
  close(1,R*R+S*S+2*R*S*Math.cos(t/2));
  close(r*r,R*R+S*S+2*R*S*Math.cos(3*t/2));
  close(1-r*r,8*R*S*Math.cos(t/2)*Math.sin(t/2)**2);
  orbits++;
}
assert(differenceCases>50000&&orbits===1600);
console.log({differenceCases,orbits});
