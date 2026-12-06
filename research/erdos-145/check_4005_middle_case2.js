// Middle Case 2 widths at comparison 4.005: degree (5,3,0) and (4,2,0).
// The last cap uses the general three-root flags with its stronger
// sixth-jet bound, not the old top-stage single-pole bridge whose
// contour ordering fails after widening. The (5,2,0) and stage-width
// balanced checks need their own widened replay. Here move the ten-column
// join to .1717 and the thirteen-column join to .17621. Neither earlier
// join has the desired strict margin at the actual new p ceiling.
;(()=>{
const Q=576000000n, mu=28800n, eps=576000n, d=4608000n;
let r4=1,r3=1,zero=1,count=0;
for(const h of [93646080n,95385600n]){
 const v=Q-h,p=4n*h/3n+318528n,raw=3n*Q+7n*p-2n*v;
 
 const top=(raw+15n)/16n+mu;
 if(!(4n*top<v&&v<5n*top))throw Error("raw weights");
 for(const z of [h-mu,top]){
   const T=2n*z-p-eps,E=7n*(z+mu)-v,E4=6n*(z+mu)-v;
   const zf=[7n*T-2n*E-6n*mu,v-E-6n*(z-T)-6n*mu,6n*T-2n*E4-5n*mu,v-E4-5n*(z-T)-5n*mu,T,z-T,2n*T-E4];
   if(zf.some(x=>x<=0n))throw Error("zero-free condition");
   zero=Math.min(zero,Number(zf.reduce((a,b)=>a<b?a:b))/Number(Q));
   for(const s of [T,z]){
     const b=E4>s?E4-s:0n,rho=[eps,b+eps,(5n*z-v-s+b+2n)/3n+eps].reduce((a,b)=>a>b?a:b);
     const a1=v-5n*(z-s),a2=6n*s-E4,beta=(a1<a2?a1:a2)-E4-7n*mu;
     if(!(rho<s&&rho>b&&5n*z-v-s+b-3n*rho+5n*mu<0n&&beta>0n))throw Error("four-root scales");
     const H=2n*(s-rho)+beta,N=(2n*z-p-rho)*H-2n*(s-rho)**2n;
     if(1000n*N<=10n*Q*H)throw Error("four-root margin");
     r4=Math.min(r4,Number(N)/Number(Q*H));count++;
   }
   
   for(const s of [T,(E+2n*d+2n)/3n]){
     const u=s-d,rho=eps,a1=v-6n*(z-u),a2=4n*u,beta=(a1<a2?a1:a2)-3n*u-6n*mu-9n*d;
     if(!(u>rho&&z>s&&6n*z-v-3n*u+6n*mu<0n&&rho>6n*mu&&beta>0n))throw Error("three-root scales");
     const H=6n*(s-rho)+beta,N=(2n*z-p-rho)*H-6n*(s-rho)**2n;
     if(N<=0n)throw Error("three-root margin");
     r3=Math.min(r3,Number(N)/Number(Q*H));count++;
   }
 }
}
console.log({count,r4,r3,zero});

})();
;(()=>{

const mu=.00005, e=.0001, min=Math.min,max=Math.max;
function quadratic(F,L,M,A,H,C){
 let q=(x,y)=>F+L*x+M*y+A*x*x+H*x*y+C*y*y;
 let v=min(F,q(1,0),q(0,1));
 const f=(x,y)=>{if(x>=0&&y>=0&&x+y<=1)v=min(v,q(x,y));};
 let x;
 f(-L/(2*A),0);f(0,-M/(2*C));
 x=(-L+M-H+2*C)/(2*(A-H+C));f(x,1-x);
 const D=4*A*C-H*H;f((-2*C*L+H*M)/D,(-2*A*M+H*L)/D);
 return v;
}
function mag(h,z,s,u,w,kind,K1,K2){
 const p=4*h/3+.000553,v=1-h,E=s+u+w,b=u+w,d=s-u;
 if(kind===0){const R=2*z-p-e;return min(R-s,7*R-2*E-6*mu,v-E-6*(z-R)-6*mu,z-R);}
 if(kind===1){const K=K1,R=max(u+e,(K*z-v-s+b)/(K-2)+e,2*b/(K-1)+e);
  const be=min(v-K*(z-s),(K+1)*s-E)-E-(K+2)*mu,H=s-R+be/2;
  return H>0?min(s-R,be,2*z-p-R-(s-R)**2/H):-1;
 }
 if(kind===2){const R=max(w+e,(6*z-v-s-u+w+6*mu)/2+e,(2*w+6*mu)/3+e);
  const be1=min(v-K1*(z-s),(K1+1)*s-E)-E-(K1+2)*mu;
  const be2=min(v-K2*(z-u)+s-u,(K2-1)*u-w)-K2*mu-2*u-w;
  const t1=(s+u)/2+be1/4,t2=u+be2/4;
  const g=quadratic(2*z-p-R,2*(R-s),2*(R-u),s/2+t1/2+be1/4-R,u+min(t1,t2)-2*R,u/2+t2/2+be2/4-R);
  return min(u-R,s-u-e,be1,be2,t1-R,t2-R,g);
 }
 if(kind===3){const R=max(w+e,(6*z-v-s-u+w+6*mu)/2+e,(2*w+6*mu)/3+e);
  const be=min(v-K1*(z-u)+d,(K1-1)*u-w)-K1*mu-2*u-w-3*d-4*mu;
  const H=s-R+be/4;
  return H>0?min(u-R,be,2*z-p-R-(s-R)**2/H):-1;
 }

 if(kind===5){const R=e+6*mu;
  const b1=min(v-K1*(z-s),(K1+1)*s-E)-K1*mu-E-2*mu;
  const b2=min(v-K2*(z-w)+E-3*w,(K2-2)*w)-K2*mu-3*w-4*(u-w);
  const t1=E/3+b1/6,t2=w+b2/6;
  const g=quadratic(2*z-p-R,2*(R-s),2*(R-u),s/2+t1/2+b1/4-R,u+min(t1,t2)-2*R,u/2+t2/2+b2/8-R);
  return min(w-R,s-u-e,b1,b2,t1-R,t2-R,v+E-6*z-6*mu,g);
 }
 if(kind===4){const R=e+6*mu, d3=s-w;
  const be=min(v-6*(z-w),4*w)-3*w-6*mu-9*d3;
  const H=s-R+be/6;
  return H>0?min(z-s-e,w-R,be,v+3*w-6*z-6*mu,2*z-p-R-(s-R)**2/H):-1;
 }
}
const methods=[[0,0,0],[1,5,0],[1,6,0],[2,5,5],[2,6,5],[2,6,6],[2,7,5],[2,7,6],[2,7,7],[3,6,0],[3,7,0],[4,6,0],[5,5,6],[5,6,5],[5,6,6],[5,7,6],[5,7,7]];

// Float scores only choose a heuristic subdivision/method; every accepted box
// has all 32 vertices verified in exact BigInt arithmetic by exact().
// Domain variables in order: h, z, s, u, w. Bounds are outward-rounded.
const Q=12000000, coeff=[
 [[1,-1,0,0,0],600],
 [[-34,48,0,0,0],3*Q+21*6636+48*600],
 [[-4,6,-3,0,0],3*(6636+1200)],
 [[0,-1,1,0,0],0],
 [[0,0,-1,1,0],0],
 [[0,0,0,-1,1],0],
 [[-1,-7,1,1,1],7*600-Q]
];
function tighten(lo,hi){
 for(let iter=0;iter<3;iter++){
  let changed=false;
  for(const [A,C] of coeff){
   let m=0;for(let i=0;i<5;i++)m+=A[i]*(A[i]>0?lo[i]:hi[i]);
   if(m>C)return false;
   for(let i=0;i<5;i++)if(A[i]){
    if(A[i]>0){const u=lo[i]+Math.ceil((C-m)/A[i]);if(u<hi[i]){hi[i]=u;changed=true;}}
    else{const l=hi[i]+Math.floor((C-m)/A[i]);if(l>lo[i]){lo[i]=l;changed=true;}}
   }
  }
  if(!changed)break;
 }
 return true;
}

function exact(t,method){
 const d=240n, q=BigInt(Q)*d, m=600n*d, e=1200n*d;
 const [h,z,s,u,w]=t.map(x=>BigInt(x)*d);
 const [ki,k1,k2]=methods[method],K1=BigInt(k1),K2=BigInt(k2);
 const v=q-h,p=4n*h/3n+6636n*d,E=s+u+w,b=u+w,D=s-u;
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
  const K=K1,R=max(u+e,(K*z-v-s+b)/(K-2n)+e,2n*b/(K-1n)+e);
  const be=min(v-K*(z-s),(K+1n)*s-E)-E-(K+2n)*m;
  return be>0n&&K*z-v-s+b-(K-2n)*R+K*m<0n&&2n*b-(K-1n)*R+K*m<0n&&uni(R,2n,2n*(s-R)+be);
 }
 if(ki===2||ki===3){
  const R=max(w+e,(6n*z-v-s-u+w+6n*m)/2n+e,(2n*w+6n*m)/3n+e);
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
function check(lo,hi){
 const c=lo.map((x,i)=>(x+hi[i])/(2*Q));
 const mm=methods.map((m,i)=>[mag(...c,...m),i]).sort((a,b)=>b[0]-a[0]);
 const targets=mm.filter(x=>x[0]>.000001);
 for(const [val,i] of targets){
  const d=methods[i];let pass=true,minv=1;
  for(let mask=0;mask<32;mask++){
   const t=lo.map((x,j)=>(mask&(1<<j)?hi[j]:x)/Q);
   const v=mag(...t,...d);
   if(v<=.000001){pass=false;break;}minv=Math.min(minv,v)
  }
  if(pass){
  for(let mask=0;mask<32;mask++)
    if(!exact(lo.map((x,j)=>mask&(1<<j)?hi[j]:x),i)){pass=false;break;}
  if(pass)return [i,minv];
 }
 }
 return null;
}
function recurse(limit){
let count=0,dead=0, leaves=0, visits=0, depth=0, least=1, kinds=new Array(methods.length).fill(0);let stack=[[[1950960,1950360,0,0,0],[1987200,2160000,2160000,2160000,2160000],0]],fail;
while(stack.length){
 if(++visits>limit){fail="too many";break;}
 let [lo,hi,d]=stack.pop();depth=Math.max(depth,d);
 if(!tighten(lo,hi)){dead++;continue;}
 const res=check(lo,hi);
 if(res){kinds[res[0]]++;least=Math.min(least,res[1]);leaves++;continue;}
 let j=0;
 const w=[1,3,1.5,1.5,1.5];
 for(let i=1;i<5;i++)if(w[i]*(hi[i]-lo[i])>w[j]*(hi[j]-lo[j]))j=i;
 let m=Math.floor((lo[j]+hi[j])/2);
 if(m<=lo[j]||m>=hi[j]){fail={lo,hi};break;}
 const l=lo.slice(),r=hi.slice(); l[j]=m;r[j]=m;
 stack.push([l,hi,d+1],[lo,r,d+1]);
}
return {visits,dead,leaves,depth,least,kinds,fail};
}

const result=recurse(2500000);
if(result.fail || result.leaves===0)throw Error(JSON.stringify(result));
console.log(result);

})();
;(()=>{

const mu=.00005, e=.0001, min=Math.min,max=Math.max;
function quadratic(F,L,M,A,H,C){
 let q=(x,y)=>F+L*x+M*y+A*x*x+H*x*y+C*y*y;
 let v=min(F,q(1,0),q(0,1));
 const f=(x,y)=>{if(x>=0&&y>=0&&x+y<=1)v=min(v,q(x,y));};
 let x;
 f(-L/(2*A),0);f(0,-M/(2*C));
 x=(-L+M-H+2*C)/(2*(A-H+C));f(x,1-x);
 const D=4*A*C-H*H;f((-2*C*L+H*M)/D,(-2*A*M+H*L)/D);
 return v;
}
function mag(h,z,s,u,w,kind,K1,K2){
 const p=4*h/3+.000575,v=1-h,E=s+u+w,b=u+w,d=s-u;
 if(kind===0){const R=2*z-p-e;return min(R-s,7*R-2*E-6*mu,v-E-6*(z-R)-6*mu,z-R);}
 if(kind===1){const K=K1,R=max(u+e,(K*z-v-s+b)/(K-2)+e,2*b/(K-1)+e);
  const be=min(v-K*(z-s),(K+1)*s-E)-E-(K+2)*mu,H=s-R+be/2;
  return H>0?min(s-R,be,2*z-p-R-(s-R)**2/H):-1;
 }
 if(kind===2){const R=max(w+e,(6*z-v-s-u+w+6*mu)/2+e,(2*w+6*mu)/3+e);
  const be1=min(v-K1*(z-s),(K1+1)*s-E)-E-(K1+2)*mu;
  const be2=min(v-K2*(z-u)+s-u,(K2-1)*u-w)-K2*mu-2*u-w;
  const t1=(s+u)/2+be1/4,t2=u+be2/4;
  const g=quadratic(2*z-p-R,2*(R-s),2*(R-u),s/2+t1/2+be1/4-R,u+min(t1,t2)-2*R,u/2+t2/2+be2/4-R);
  return min(u-R,s-u-e,be1,be2,t1-R,t2-R,g);
 }
 if(kind===3){const R=max(w+e,(6*z-v-s-u+w+6*mu)/2+e,(2*w+6*mu)/3+e);
  const be=min(v-K1*(z-u)+d,(K1-1)*u-w)-K1*mu-2*u-w-3*d-4*mu;
  const H=s-R+be/4;
  return H>0?min(u-R,be,2*z-p-R-(s-R)**2/H):-1;
 }

 if(kind===5){const R=e+6*mu;
  const b1=min(v-K1*(z-s),(K1+1)*s-E)-K1*mu-E-2*mu;
  const b2=min(v-K2*(z-w)+E-3*w,(K2-2)*w)-K2*mu-3*w-4*(u-w);
  const t1=E/3+b1/6,t2=w+b2/6;
  const g=quadratic(2*z-p-R,2*(R-s),2*(R-u),s/2+t1/2+b1/4-R,u+min(t1,t2)-2*R,u/2+t2/2+b2/8-R);
  return min(w-R,s-u-e,b1,b2,t1-R,t2-R,v+E-6*z-6*mu,g);
 }
 if(kind===4){const R=e+6*mu, d3=s-w;
  const be=min(v-6*(z-w),4*w)-3*w-6*mu-9*d3;
  const H=s-R+be/6;
  return H>0?min(z-s-e,w-R,be,v+3*w-6*z-6*mu,2*z-p-R-(s-R)**2/H):-1;
 }
}
const methods=[[0,0,0],[1,5,0],[1,6,0],[2,5,5],[2,6,5],[2,6,6],[2,7,5],[2,7,6],[2,7,7],[3,6,0],[3,7,0],[4,6,0],[5,5,6],[5,6,5],[5,6,6],[5,7,6],[5,7,7]];

// Float scores only choose a heuristic subdivision/method; every accepted box
// has all 32 vertices verified in exact BigInt arithmetic by exact().
// Domain variables in order: h, z, s, u, w. Bounds are outward-rounded.
const Q=12000000, coeff=[
 [[1,-1,0,0,0],600],
 [[-34,48,0,0,0],3*Q+21*6900+48*600],
 [[-4,6,-3,0,0],3*(6900+1200)],
 [[0,-1,1,0,0],0],
 [[0,0,-1,1,0],0],
 [[0,0,0,-1,1],0],
 [[-1,-6,1,1,1],6*600-Q]
];
function tighten(lo,hi){
 for(let iter=0;iter<3;iter++){
  let changed=false;
  for(const [A,C] of coeff){
   let m=0;for(let i=0;i<5;i++)m+=A[i]*(A[i]>0?lo[i]:hi[i]);
   if(m>C)return false;
   for(let i=0;i<5;i++)if(A[i]){
    if(A[i]>0){const u=lo[i]+Math.ceil((C-m)/A[i]);if(u<hi[i]){hi[i]=u;changed=true;}}
    else{const l=hi[i]+Math.floor((C-m)/A[i]);if(l>lo[i]){lo[i]=l;changed=true;}}
   }
  }
  if(!changed)break;
 }
 return true;
}

function exact(t,method){
 const d=240n, q=BigInt(Q)*d, m=600n*d, e=1200n*d;
 const [h,z,s,u,w]=t.map(x=>BigInt(x)*d);
 const [ki,k1,k2]=methods[method],K1=BigInt(k1),K2=BigInt(k2);
 const v=q-h,p=4n*h/3n+6900n*d,E=s+u+w,b=u+w,D=s-u;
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
  const K=K1,R=max(u+e,(K*z-v-s+b)/(K-2n)+e,2n*b/(K-1n)+e);
  const be=min(v-K*(z-s),(K+1n)*s-E)-E-(K+2n)*m;
  return be>0n&&K*z-v-s+b-(K-2n)*R+K*m<0n&&2n*b-(K-1n)*R+K*m<0n&&uni(R,2n,2n*(s-R)+be);
 }
 if(ki===2||ki===3){
  const R=max(w+e,(6n*z-v-s-u+w+6n*m)/2n+e,(2n*w+6n*m)/3n+e);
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
function check(lo,hi){
 const c=lo.map((x,i)=>(x+hi[i])/(2*Q));
 const mm=methods.map((m,i)=>[mag(...c,...m),i]).sort((a,b)=>b[0]-a[0]);
 const targets=mm.filter(x=>x[0]>.000001);
 for(const [val,i] of targets){
  const d=methods[i];let pass=true,minv=1;
  for(let mask=0;mask<32;mask++){
   const t=lo.map((x,j)=>(mask&(1<<j)?hi[j]:x)/Q);
   const v=mag(...t,...d);
   if(v<=.000001){pass=false;break;}minv=Math.min(minv,v)
  }
  if(pass){
  for(let mask=0;mask<32;mask++)
    if(!exact(lo.map((x,j)=>mask&(1<<j)?hi[j]:x),i)){pass=false;break;}
  if(pass)return [i,minv];
 }
 }
 return null;
}
function recurse(limit){
let count=0,dead=0, leaves=0, visits=0, depth=0, least=1, kinds=new Array(methods.length).fill(0);let stack=[[[2037600,2037000,0,0,0],[2060400,2214000,2214000,2214000,2214000],0]],fail;
while(stack.length){
 if(++visits>limit){fail="too many";break;}
 let [lo,hi,d]=stack.pop();depth=Math.max(depth,d);
 if(!tighten(lo,hi)){dead++;continue;}
 const res=check(lo,hi);
 if(res){kinds[res[0]]++;least=Math.min(least,res[1]);leaves++;continue;}
 let j=0;
 const w=[1,3,1.5,1.5,1.5];
 for(let i=1;i<5;i++)if(w[i]*(hi[i]-lo[i])>w[j]*(hi[j]-lo[j]))j=i;
 let m=Math.floor((lo[j]+hi[j])/2);
 if(m<=lo[j]||m>=hi[j]){fail={lo,hi};break;}
 const l=lo.slice(),r=hi.slice(); l[j]=m;r[j]=m;
 stack.push([l,hi,d+1],[lo,r,d+1]);
}
return {visits,dead,leaves,depth,least,kinds,fail};
}

const result=recurse(2500000);
if(result.fail || result.leaves===0)throw Error(JSON.stringify(result));
console.log(result);

})();

;(()=>{
const Q=192000000n,mu=9600n;
for(const h of [32601600n,32966400n]){
 const v=Q-h,p=4n*h/3n+110400n,raw=3n*Q+7n*p-2n*v;
 
 const top=(raw+15n)/16n+mu;
 if(!(4n*top<v&&v<5n*top&&top*10000n<1845n*Q))throw Error("top order");
 for(const z of [h-mu,top]){
  const E=6n*(z+mu)-v,T=2n*z-p-19200n;
  if(!(7n*T-2n*E>6n*mu&&v-E-6n*(z-T)>6n*mu&&z>T))throw Error("top root-free");
 }
}
})();
;(()=>{
// Ten and thirteen columns on .1717-.17621 and .17621-.181401, respectively.
const Q=3000000000000n,eta=300000n;
for(const [H,m] of [[171700000000n,10],[176210000000n,13]]){
 const h=3n*H,p=4010n*H/1000n+3000000n,v=Q-h;
 const tn=p*(Q-2n*p)+eta*v;
 const M=m===10?[(43n*h-2n*Q-13n*p-45n*eta)*v-16n*tn]:
 [(74n*h-Q-28n*p-78n*eta)*v-36n*tn,(75n*h-2n*Q-28n*p-78n*eta)*v-30n*tn];
 if(M.some(x=>x<=0n))throw Error("higher chart margin");
}
// t along the actual p ceiling has derivative <.4 on this band:
// use p>=.229, v>=.8183, p'<=1.336 and p(1-2p)<=1/8.
// Across p from .19 to the ceiling, 5t<v<7t by the same crude bounds;
// p<=.19 is covered by Chan (24). All integer costs increase in p
// and both affine-envelope chart margins increase along the ceiling.
console.log("middle terminal, root-free, and higher chart margins passed");
})();
