// Erdős #132: exact arithmetic for two triangular patches, rotation in Q(sqrt(2),sqrt(-3)).
import assert from 'node:assert/strict';
const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c+2n*b*d,a*d+b*c],sc=([a,b],h)=>[a*h,b*h];
const fkey=x=>x.join(',');
const sq=x=>mul(x,x), dot=([x,y],[u,v])=>add(mul(x,u),sc(mul(y,v),3n));
const norm=z=>dot(z,z);
const vs=([x,y],[u,v])=>[sub(x,u),sub(y,v)];
const fldNorm=([x,y])=>x*x-2n*y*y;
let pairs=0,labels=0,recoveries=0,checks=0;
for(const j of [1n,2n,3n,7n,11n,37n,2n**80n]){
  const a=1n-6n*j*j,b=2n*j,q=1n+6n*j*j;
  assert.equal(a*a+6n*b*b,q*q);
  const X=Array.from({length:49},(_,u)=>[BigInt(u%7-3),BigInt(Math.floor(u/7)-3)]);
  const Y=X.filter(([c,d])=>c*c+d*d<=10n);
  const disp=([x,y],[u,v])=>[[q*x-a*u,3n*b*v],[q*y-a*v,-b*u]];
  const seen=new Set(),all=[];
  for(const x of X)for(const y of Y){
    const z=disp(x,y),key=z.map(fkey).join(';');assert.ok(!seen.has(key));seen.add(key);all.push(z);
  }
  for(const [U,V] of [[[0n,0n],[0n,0n]],disp([1n,-1n],[2n,0n]),disp([-1n,1n],[-1n,-2n])]){
    const C=[sc(U,-1n),sc(V,-1n)],groups=new Map();
    for(const Z of all){
      const W=[add(C[0],Z[0]),add(C[1],Z[1])], n=norm(W),key=fkey(n);
      if(!groups.has(key))groups.set(key,[]);
      groups.get(key).push(Z);
      assert.ok(fldNorm(n)>=0n);pairs++;
    }
    labels+=groups.size;
    for(const g of groups.values())if(g.length>=3){
      const [o,p,r]=g,u=vs(p,o),v=vs(r,o);
      const S=sub(norm(o),norm(p)),T=sub(norm(o),norm(r));
      const D=sc(sub(mul(u[0],v[1]),mul(u[1],v[0])),12n);
      assert.notEqual(fkey(D),'0,0');
      const CX=sc(sub(mul(S,v[1]),mul(u[1],T)),6n);
      const CY=sc(sub(mul(u[0],T),mul(S,v[0])),2n);
      assert.deepEqual(CX,mul(D,C[0]));assert.deepEqual(CY,mul(D,C[1]));
      const key=z=>fkey(norm([add(CX,mul(D,z[0])),add(CY,mul(D,z[1]))]));
      const n0=key(o);
      for(const z of g){assert.equal(key(z),n0);checks++;}
      recoveries++;
    }
  }
}
assert.ok(recoveries>0);
console.log(JSON.stringify({pairs,labels,recoveries,checks}));
