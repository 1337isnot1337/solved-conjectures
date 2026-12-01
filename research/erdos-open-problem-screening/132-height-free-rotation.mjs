// Erdős #132: exact rotation specialization and Eisenstein denominator-clique checks.
import assert from 'node:assert/strict';
const plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n));
const neg=a=>a.map(x=>-x);
const prod=(a,b)=>{const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c;};
const value=(a,u)=>a.reduceRight((x,c)=>x*u+c,0n);
function poly(f){const z=f(0n),p=f(1n),m=f(-1n);return [z,(p-m)/2n,(p+m)/2n-z];}
const R=u=>[1n-3n*u*u,2n*u,1n+3n*u*u];
const dot=([x,y],[z,w])=>x*z+3n*y*w;
const norm=x=>dot(x,x);
const sub=([x,y],[a,b])=>[x-a,y-b];
function info([x,y],u){
  const [a,b,d]=R(u),rot=[a*y[0]-3n*b*y[1],b*y[0]+a*y[1]];
  const v=sub(x.map(t=>d*t),rot);
  const m=d*(norm(x)+norm(y))-2n*dot(x,rot);
  assert.equal(norm(v),d*m);
  return [2n*v[0],6n*v[1],m];
}
function determinant(M){
  if(M.length===1)return M[0][0];
  return M[0].map((x,j)=>prod(j%2?neg(x):x,determinant(M.slice(1).map(a=>a.filter((_,k)=>k!==j))))).reduce(plus);
}
let fibers=0,flex=0,isolated=0,minorChecks=0;
const X=Array.from({length:25},(_,i)=>[BigInt(i%5-2),BigInt(Math.floor(i/5)-2)]);
const xy=X.flatMap(x=>X.map(y=>[x,y]));
for(const u0 of [0n,1n,2n,3n,7n,101n]){
  const [,,d0]=R(u0);
  const labels=new Map();
  for(const P of xy){
    const [a,b,d]=info(P,u0),key=(d+a-2n*b).toString(),v=a+','+b;
    if(!labels.has(key))labels.set(key,new Map());labels.get(key).set(v,P);
  }
  for(const g of labels.values())if(g.size>=3){
    const seed=[...g.values()],base=seed[0], rows=seed.slice(1).map(p=>[0,1,2].map(i=>poly(u=>info(p,u)[i]-info(base,u)[i])));
    let axes;
    for(let i=0;i<rows.length&&!axes;i++)for(let j=i+1;j<rows.length&&!axes;j++){
      const Q=determinant([rows[i].slice(0,2),rows[j].slice(0,2)]);
      if(value(Q,u0)!==0n)axes=[i,j,Q];
    }
    assert.ok(axes);
    const [i,j,Q]=axes;
    const polys=rows.map(v=>determinant([rows[i],rows[j],v]));
    assert.ok(polys.every(f=>value(f,u0)===0n));minorChecks+=polys.length;
    if(polys.some(f=>f.some(Boolean)))isolated++;
    else{
      let u=0n;
      while(value(Q,u)===0n||new Set(seed.map(p=>info(p,u).slice(0,2).join(','))).size<seed.length)u++;
      const A=rows[i].map(f=>value(f,u)),B=rows[j].map(f=>value(f,u));
      const den=value(Q,u),C0=A[1]*B[2]-A[2]*B[1],C1=A[2]*B[0]-A[0]*B[2];
      assert.ok(rows.every(row=>value(row[0],u)*C0+value(row[1],u)*C1+value(row[2],u)*den===0n));
      flex++;
    }
    fibers++;
  }
}
const primes=[7n,13n,19n,31n,37n,43n];
const wt=v=>v.reduce((x,e,i)=>x*primes[i]**BigInt(Math.abs(e)),1n);
const gap=(v,w)=>v.map((x,i)=>x-w[i]);
let checks=0,cliques=0;
for(let h=0;h<250;h++){
  const P=Array.from({length:12},(_,j)=>primes.map((_,i)=>((19*h+27*j+j*j+91*i+5*i*j)%11)-5));
  let W=0n,a,b;
  for(const v of P)for(const w of P)if(wt(gap(v,w))>W){W=wt(gap(v,w));a=v;b=w;}
  const e=gap(b,a);
  for(const z of P){
    const v=gap(z,a),u=v.map((x,i)=>Math.min(Math.max(x,Math.min(0,e[i])),Math.max(0,e[i]))),f=gap(v,u);
    assert.equal(wt(v)*wt(gap(v,e)),W*wt(f)**2n);
    assert.ok(wt(f)**2n<=W);
    checks++;
  }
  cliques++;
}
assert.ok(flex>0&&isolated>0);
console.log(JSON.stringify({fibers,flex,isolated,minorChecks,cliques,checks}));
