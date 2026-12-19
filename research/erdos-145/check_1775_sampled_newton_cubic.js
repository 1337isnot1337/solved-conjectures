// Erdős #145: exact cubic arithmetic at proposed width .1775.
"use strict";
const M=256,S=1000000*M*M,z0=177450*M,zt=205500*M;
const v=822500*M*M,mu=50*M*M,m=7,n=6,cost=12*S;
const B=k=>k*(k-1)/2;
function match(a){
 const f=Array(1<<n).fill(-Infinity); f[0]=0;
 for(let mask=0;mask<(1<<n)-1;mask++){
  let j=0;for(let t=mask;t;t&=t-1)j++;
  for(let k=0;k<n;k++)if(!(mask&(1<<k)))f[mask|(1<<k)]=Math.max(f[mask|(1<<k)],f[mask]+a[j][k]);
 }
 return f.at(-1);
}
let count=0,sub=0,least=Infinity;
function test(zA,zB,qA,qB,depth=0){
 const mat=Array.from({length:n},(_,j)=>Array.from({length:n},(_,i)=>{
 const r=Math.floor((j+1)/2)+1,k=m+i;let ma=-Infinity,mb=-Infinity,md=-Infinity;
 for(const Z of [zA,zB])for(const q of [qA,qB]){
  const z=Z*M,s=Z*q;
  ma=Math.max(ma,Math.max(0,(k-j-3*r-1)*s+5*r*mu)-k*z);
  mb=Math.max(mb,Math.max(0,(k-j-4*r-1)*s+r*(5*mu+5*z-v))-k*z);
  md=Math.max(md,Math.max(-k*z,k*mu-v-j*s));
 }
 return Math.min(ma,mb,md);
 }));
 const margin=B(m)*zA*M-cost-match(mat);
 if(!Number.isSafeInteger(margin))throw Error("not integer");
 if(margin>0){count++;least=Math.min(least,margin);return;}
 if(depth>25)throw Error("depth");
 sub++;
 if(3*(zB-zA)*M>=zA*(qB-qA)){
  const z=(zA+zB)/2;if(!Number.isSafeInteger(z))throw Error("z grid");
  test(zA,z,qA,qB,depth+1);test(z,zB,qA,qB,depth+1);
 }else{
  const q=(qA+qB)/2;if(!Number.isSafeInteger(q))throw Error("s grid");
  test(zA,zB,qA,q,depth+1);test(zA,zB,q,qB,depth+1);
 }
}
test(z0,zt,0,M);
console.log({positiveCells:count,splits:sub,margin:least/S});

// Recheck scalar losses and outer endpoints inherited from .17875.
const Q=1000000000n,H=177500000n,V=Q-H,offset=100n,eta=50000n,max=(a,b)=>a>b?a:b;
{
 const q=Q,h=H,v=V,A=246600000n,B=334600000n,L=177400000n,
    I=352000000n,R=411600000n,z0=h-eta,zt=205500000n,mu=50000n,lambda=1000000n;
 const t=p=>p*(q-2n*p)+offset*v, maxT=q*q/8n+offset*v;
 const split=286000000n,cubic=234000000n,pHi=290000000n;
 const checks=[
  t(L),t(R),(h-eta)*v-maxT,v*v-5n*maxT,
  7n*t(L)-v*v,7n*t(A)-v*v,v+q-4n*A,
  (28n*(h-eta)+v-3n*q-7n*A)*v-7n*t(A),
  15n*(h-eta)-4n*(q-B),v*v-6n*t(I),
  21n*(h-eta)-9n*q+15n*I,q-h-2n*I,2n*z0-I,
  q-h-2n*A,6n*260000000n-q-2n*h,q-h-3n*260000000n,
  4n*z0-q+2n*L,q-h-4n*201000000n,q-h-3n*cubic,
  8n*201000000n-q-3n*h,5n*201000000n-q,3n*z0-q+2n*cubic,
  4n*I-h-q,2n*(q-h)-3n*R,h-10000n-L,R-(q-h)/2n-10000n,
  z0-2n*lambda,171n*z0-9n*q-63n*B-171n*lambda,
  v-4n*zt-9n*mu,5n*zt-v,5n*z0-v,
  171n*z0-9n*q-63n*split-32n*(5n*z0-v+5n*mu),
  171n*z0-23n*q-14n*B-32n*(5n*z0-v+5n*mu),
  171n-5n*32n,7n*split-2n*q,
  15n*zt+v-3n*q-3n*split,15n*zt+v-5n*q+4n*split,
  171n*z0-9n*q-63n*pHi-32n*(5n*z0-v+5n*mu),
 ];
 let simple=0n,doubled=0n;
 for(let j=0n;j<9n;j++){const r=(j+1n)/2n+1n,k=18n-j;
   simple+=max(0n,k-j-3n*r-1n);doubled+=max(0n,k-j-3n);}
 if(simple!==32n||doubled!==64n)throw Error("mixed pole endpoint permutations");
 checks.push(15n*zt+v-3n*q-3n*pHi);
 for(const [i,g] of checks.entries())if(g<=0n)throw Error("scalar "+i+": "+g);
 console.log({scalarChecks:checks.length,smallestPoleBandMargin:String(checks[37]),terminalMixedMargin:String(checks.at(-1))});
}
