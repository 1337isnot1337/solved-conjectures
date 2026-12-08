// Erdős dot 2, #145: raw B3 mask and exact contour-method obstruction.
// This tests a higher-width component reduction, not a moment theorem.
"use strict";
const methods=[[0,0,0],[1,5,0],[1,6,0],[1,7,0],[2,5,5],[2,6,5],[2,6,6],[2,7,5],[2,7,6],[2,7,7],[3,6,0],[3,7,0],[4,6,0],[5,5,6],[5,6,5],[5,6,6],[5,7,6],[5,7,7]];

// Float scores only choose a heuristic subdivision/method; every accepted box
// has all 32 vertices verified in exact BigInt arithmetic by exact().
// Domain variables in order: h, z, s, u, w. Bounds are outward-rounded.
const Q=12000000, coeff=[
 [[1,-1,0,0,0],600],
 [[-10263,14400,0,0,0],900*Q+21*300*12+14400*600],
 [[-403,600,-300,0,0],300*(12+1200)],
 [[0,-1,1,0,0],0],
 [[0,0,-1,1,0],0],
 [[0,0,0,-1,1],0],
 [[-1,-7,1,1,1],7*600-Q]
];
function exact(t,method){
 const d=2400n, q=BigInt(Q)*d, m=600n*d, e=1200n*d;
 const [h,z,s,u,w]=t.map(x=>BigInt(x)*d);
 const [ki,k1,k2]=methods[method],K1=BigInt(k1),K2=BigInt(k2);
 const v=q-h,p=403n*h/300n+12n*d,E=s+u+w,b=u+w,D=s-u;
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 const uni=(R,a,B)=>B>0n&&s>R&&(2n*z-p-R)*B>a*(s-R)**2n;
 function bi(F,L,M,A,H,C){
  let pass=true;
  const test=(x,y,d)=>{
   if(d<0n){d=-d;x=-x;y=-y}
   if(d>0n&&x>=0n&&y>=0n&&x+y<=d)
    if(F*d*d+(L*x+M*y)*d+A*x*x+H*x*y+C*y*y<=0n)pass=false;
  };
  test(0n,0n,1n);test(1n,0n,1n);test(0n,1n,1n);
  test(-L,0n,2n*A);test(0n,-M,2n*C);
  let d0=2n*(A-H+C),n0=-L+M-H+2n*C;
  test(n0,d0-n0,d0);
  test(-2n*C*L+H*M,-2n*A*M+H*L,4n*A*C-H*H);
  return pass;
 }
 if(ki===0){const R=2n*z-p-e;return min(R-s,7n*R-2n*E-6n*m,v-E-6n*(z-R)-6n*m,z-R)>0n}
 if(ki===1){
  const K=K1,R=max(u+e,(K*z-v-s+b+K*m)/(K-2n)+e/100n,(2n*b+K*m)/(K-1n)+e/100n);
  const be=min(v-K*(z-s),(K+1n)*s-E)-E-(K+2n)*m;
  return be>0n&&K*z-v-s+b-(K-2n)*R+K*m<0n&&2n*b-(K-1n)*R+K*m<0n&&uni(R,2n,2n*(s-R)+be);
 }
 if(ki===2||ki===3){
  const R=max(w+e,(6n*z-v-s-u+w+6n*m)/2n+e/100n,(2n*w+6n*m)/3n+e/100n);
  if(!(u>R&&6n*z-v-s-u+w-2n*R+6n*m<0n&&2n*w-3n*R+6n*m<0n))return false;
  if(ki===3){
   const be=min(v-K1*(z-u)+D,(K1-1n)*u-w)-K1*m-2n*u-w-3n*D-4n*m;
   return be>0n&&uni(R,4n,4n*(s-R)+be);
  }
  const b1=min(v-K1*(z-s),(K1+1n)*s-E)-E-(K1+2n)*m;
  const b2=min(v-K2*(z-u)+D,(K2-1n)*u-w)-K2*m-2n*u-w;
  const t1=2n*(s+u)+b1,t2=4n*u+b2;
  return min(s-u-e,b1,b2,t1-4n*R,t2-4n*R)>0n
   &&bi(8n*(2n*z-p-R),16n*(R-s),16n*(R-u),4n*s+t1+2n*b1-8n*R,8n*u+2n*min(t1,t2)-16n*R,4n*u+t2+2n*b2-8n*R);
 }
 if(ki===4){
  const R=e+6n*m,d3=s-w,be=min(v-6n*(z-w),4n*w)-3n*w-6n*m-9n*d3;
  return min(z-s-e,w-R,be,v+3n*w-6n*z-6n*m)>0n&&uni(R,6n,6n*(s-R)+be);
 }
 if(ki===5){
  const R=e+6n*m;
  const b1=min(v-K1*(z-s),(K1+1n)*s-E)-E-(K1+2n)*m;
  const b2=min(v-K2*(z-w)+E-3n*w,(K2-2n)*w)-K2*m-3n*w-4n*(u-w);
  const t1=2n*E+b1,t2=6n*w+b2;
  return min(w-R,s-u-e,b1,b2,t1-6n*R,t2-6n*R,v+E-6n*z-6n*m)>0n
   &&bi(24n*(2n*z-p-R),48n*(R-s),48n*(R-u),12n*s+2n*t1+6n*b1-24n*R,24n*u+4n*min(t1,t2)-48n*R,12n*u+2n*t2+3n*b2-24n*R);
 }
 throw Error("method");
}

const witness=[1991610,2124165,2118037,1423700,1323154];
if(witness[0]<=1950960||witness[0]>=1991640)throw Error("h boundary");
if(!coeff.every(([A,C])=>A.reduce((acc,a,i)=>acc+a*witness[i],0)<C))throw Error("not strict interior");
if(methods.some((_,i)=>exact(witness,i)))throw Error("a contour method succeeds");

const unit=300000000000n, z=178410000n*300n, hLo=162580000n*300n,hHi=165970000n*300n;
const pHi=403n*hHi/300n+300000n;
const vMin=unit-hHi,vMax=unit-hLo;
if(!(4n*z<vMin&&vMax<5n*z))throw Error("Taylor weight order");
const support=[[0,0],[1,0],[2,0],[3,0],[4,0],[5,0],[0,1],[1,1],[2,1],[0,2]];
if(support.some(([i,j])=>i>=3&&j>=1))throw Error("forbidden multiple");
const cost=support.reduce((a,[i,j])=>a+BigInt(i)*pHi+BigInt(j)*(unit-2n*pHi),0n);
if(cost!==5n*unit+8n*pHi)throw Error("raw cost");
const margin=24n*z+3n*vMin-cost;
if(margin<=0n)throw Error("raw margin");
console.log({maskMargin:Number(margin)/Number(unit),strictWitness:witness,failedMethods:methods.length});
