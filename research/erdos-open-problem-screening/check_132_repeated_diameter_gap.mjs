import assert from 'node:assert/strict';
// #132: exact tight two-leaf diameter-star fixtures, not a proof.
// Vector coefficients stand for 1,sqrt(3),sqrt(583),sqrt(1749).
const S=10n**30n;
function sqrtFloor(k){
  let lo=0n,hi=k+1n;
  while(hi-lo>1n){ const m=(hi+lo)/2n; if(m*m<=k)lo=m;else hi=m; }
  return lo;
}
const radical=[1n,3n,583n,1749n];
const root=radical.map(k=>sqrtFloor(k*S*S));
const add=(u,v)=>u.map((a,i)=>a+v[i]);
const sub=(u,v)=>u.map((a,i)=>a-v[i]);
function mul(u,v){
  const z=[0n,0n,0n,0n];
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)z[i^j]+=u[i]*v[j]*radical[i&j];
  return z;
}
function sign(u){
  if(u.every(x=>!x))return 0;
  const mid=u.reduce((t,x,i)=>t+x*root[i],0n);
  const err=u.slice(1).reduce((t,x)=>t+(x<0n?-x:x),0n);
  assert(mid>err || mid< -err);
  return mid>0n?1:-1;
}
const compare=(x,y)=>sign(sub(x,y));
const rat=(n)=>[n,0n,0n,0n];
const params=[1n,2n,3n,4n,29n,31n,33n,35n,37n];
const scale=params.reduce((p,t)=>p*(10000n+t*t),424n);
function at(base,k){return base.map(x=>x*scale/k)}
const A=[rat(0n),rat(0n)], B=[at(rat(7n),4n),at(rat(1n),2n)], C=[B[0],B[1].map(x=>-x)];
const E=[at([7n,-2n,0n,0n],4n),rat(0n)];
const F=[at([371n,0n,2n,0n],424n),at([-106n,0n,7n,0n],424n)], G=[F[0],F[1].map(x=>-x)];
const P=[A,B,C,E,F,G];
function dist(p,q){
 const [x,y]=p.map((a,i)=>sub(a,q[i])); return add(mul(x,x),mul(y,y));
}
const one=rat(scale*scale), D=dist(A,B), zero=rat(0n);
assert(compare(D,rat(3n*scale*scale))>0);
for(const t of params){
 const b=10000n+t*t, u=at(rat(10000n-t*t),b), v=at(rat(200n*t),b);
 for(const q of [[u,v],[u,v.map(x=>-x)],[sub(B[0],u),sub(B[1],v)],[sub(C[0],u),add(C[1],v)]]){
   if([A,B,C].every(p=>compare(dist(p,q),one)<=0) &&
      P.every(p=>compare(dist(p,q),zero)>0))P.push(q);
 }
}
const eq=(a,b)=>compare(a,b)===0;
const L=P.map(a=>P.map(b=>dist(a,b)));
assert(P.length>=9);
let counts=0, sharp=0;
for(let m=0;m<1<<(P.length-6);m++){
 const p=P.map((_,i)=>i).filter(i=>i<6 || m&(1<<(i-6)));
 let red=0,blue=0,third=zero, edges=[];
 for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++){
  const a=p[i],b=p[j],d=L[a][b];
  assert(compare(d,zero)>0 && compare(d,D)<=0);
  if(eq(d,D))red++;
  else if(eq(d,one))blue++;
  else {
   assert(compare(d,one)<0);
   const c=compare(d,third);
   if(c>0){third=d;edges=[];}
   if(c>=0)edges.push([a,b]);
  }
 }
 assert.equal(red,2); assert.equal(blue,p.length+1);
 assert(edges.length>0 && edges.length<=6);
 for(const [a,b] of edges)assert(a<3 && b>=3);
 sharp=Math.max(sharp,edges.length); counts++;
}
console.log(`${counts} exact fixtures; largest third-distance multiplicity ${sharp}`);
