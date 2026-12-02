import assert from "node:assert/strict";
// Erdős #132 cubic same-winding branch difference: exact Gaussian-integer fixtures.
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b];
const scale=([a,b],s)=>[a*s,b*s], norm=([a,b])=>a*a+b*b;
const eq=(a,b)=>String(a)===String(b), zz=()=>[0,0];
const conv=(a,b)=>{const c=Array.from({length:a.length+b.length-1},zz);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));return c;};
const pow=(a,k)=>{let x=[[1,0]];while(k--)x=conv(x,a);return x;};
const star=a=>[...a].reverse().map(conj);
function mov(a,g,d){
 const p=Array.from({length:a.length},zz);
 for(let k=0;k<a.length;k++){
  const term=conv(pow([[g,0],[d,0]],k),pow([[d,0],[g,0]],a.length-1-k));
  for(let j=0;j<p.length;j++)p[j]=add(p[j],mul(a[k],term[j]));
 }return p;
}
const sdiff=(a,b)=>a.map((x,i)=>sub(x,b[i]));
let checks=0,transformed=0;
for(let d=2;d<=16;d++)for(let j=1;j<d;j++){
 const a=[[0,-j],[d,0]],b=[[0,j],[d,0]];
 const p=conv(a,star(b)), q=star(p).map(x=>scale(x,-1));
 assert(eq(conv(p,star(p)),conv(q,star(q))));
 const delta=sdiff(p,q);
 assert(eq(delta,[[0,0],[2*(d*d-j*j),0],[0,0]]));
 for(let k=-4;k<=4;k++)for(const reverse of [false,true]) {
  let h=[[-k,0],[7,0]];if(reverse)h=star(h);
  const f=conv(h,p),g=conv(h,q);
  assert(eq(conv(f,star(f)),conv(g,star(g))));
  assert(eq(sdiff(f,g),conv(h,delta)));checks++;
  for(let t=2;t<=7;t++)for(let u=-t+1;u<t;u++){
   const F=mov(f,u,t),G=mov(g,u,t),H=mov(h,u,t),Q=mov(delta,u,t);
   assert(eq(conv(F,star(F)),conv(G,star(G))));
   assert(eq(sdiff(F,G),conv(H,Q)));
   // The double orbit is z = -u/t and -t/u, including 0,infinity.
   assert(eq(Q,[[2*(d*d-j*j)*u*t,0],[2*(d*d-j*j)*(u*u+t*t),0],[2*(d*d-j*j)*u*t,0]]));
   transformed++;
  }
 }
}
console.log({checks,transformed});
