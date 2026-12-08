// Erdős dot 2, issue #1270: 4.015 cap (5,2,0) component replay.
// For at most two roots, use existing methods with w=0 and no root-sum cutoff.
// The three-root and zero-free cases are checked at exact endpoint vertices.

const mu=.000005, e=.000005, min=Math.min,max=Math.max;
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
function mag(h,z,s,u,w,kind,K1,K2,K3){
 const p=403*h/300+.000001,v=1-h,E=s+u+w,b=u+w,d=s-u;
 if(kind===0){const R=2*z-p-e;return min(R-s,8*R-2*E-7*mu,v-E-7*(z-R)-7*mu,z-R);}
 if(kind===1){const K=K1,R=max(u+e,(K*z-v-s+b+K*mu)/(K-2)+e/100,(2*b+K*mu)/(K-1)+e/100);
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

}
const methods=[[0,0,0],[1,5,0],[1,6,0],[1,7,0],[1,8,0]];
for(let j=5;j<=8;j++){
  if(j>=6)methods.push([3,j,0]);
  for(let k=5;k<=8;k++)methods.push([2,j,k]);
}

// Float scores only choose a heuristic subdivision/method; every accepted box
// has all 32 vertices verified in exact BigInt arithmetic by exact().
// Domain variables in order: h, z, s, u, w. Bounds are outward-rounded.
const Q=12000000, coeff=[
 [[1,-1,0,0,0],60],
 [[-10263,14400,0,0,0],900*Q+21*300*12+14400*60],
 [[-403,600,-300,0,0],300*(12+60)],
 [[0,-1,1,0,0],0],
 [[0,0,-1,1,0],0],
 [[0,0,0,-1,1],0]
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
 const d=5040000n, q=BigInt(Q)*d, m=60n*d, e=60n*d;
 const [h,z,s,u,w]=t.map(x=>BigInt(x)*d);
 const [ki,k1,k2,k3]=methods[method],K1=BigInt(k1),K2=BigInt(k2),K3=BigInt(k3??0);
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
 if(ki===0){const R=2n*z-p-e;return min(R-s,8n*R-2n*E-7n*m,v-E-7n*(z-R)-7n*m,z-R)>0n}
 if(ki===1){
  const K=K1,R=max(u+e,(K*z-v-s+b+K*m)/(K-2n)+e/100n,(2n*b+K*m)/(K-1n)+e/100n);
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
 throw Error("method");
}
function check(lo,hi){
 const c=lo.map((x,i)=>(x+hi[i])/(2*Q));
 const mm=methods.map((m,i)=>[mag(...c,...m),i]).sort((a,b)=>b[0]-a[0]);
 const targets=mm.filter(x=>x[0]>.00000003);
 for(const [val,i] of targets){
  const d=methods[i];let pass=true,minv=1;
  for(let mask=0;mask<32;mask++){
   const t=lo.map((x,j)=>(mask&(1<<j)?hi[j]:x)/Q);
   const v=mag(...t,...d);
   if(v<=.00000003){pass=false;break;}minv=Math.min(minv,v)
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
let count=0,dead=0, leaves=0, visits=0, depth=0, least=1, kinds=new Array(methods.length).fill(0);let stack=[[[1991640,1991580,0,0,0],[2034360,2232000,2232000,2232000,0],0]],fail;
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



const small=recurse(100000);
if(small.fail||small.leaves===0)throw Error(JSON.stringify(small));
console.log({atMostTwoRoots:small.leaves,depth:small.depth});
;(()=>{
const scale=14400n,Q=576000000n*scale,mu=2880n*scale,rootEps=57600n*scale,outerEps=576000n*scale;
let count=0,minMargin=Q;
for(const h of [95598720n*scale,97649280n*scale]){
 const v=Q-h,p=403n*h/300n+576n*scale,top=(3n*Q+7n*p-2n*v)/16n+mu;
 if(!(4n*top<v&&v<5n*top))throw Error("terminal");
 for(const z of [h-mu,top]){
  const T=2n*z-p-rootEps,E=6n*(z+mu)-v;
  if([T,z-T,2n*T-E,6n*T-2n*E-5n*mu,v-E-5n*(z-T)-5n*mu,8n*T-4n*z-7n*mu,v-2n*z-7n*(z-T)-7n*mu].some(x=>x<=0n))throw Error("zero-free");
  for(const s of [T,z]){
   const b=E>s?E-s:0n;
   const R=[outerEps,b+outerEps,(5n*z-v-s+b)/3n+outerEps].reduce((a,b)=>a>b?a:b);
   const beta=(v-5n*(z-s)<6n*s-E?v-5n*(z-s):6n*s-E)-E-7n*mu;
   if(!(R<s&&R>b&&5n*z-v-s+b-3n*R+5n*mu<0n&&2n*b<4n*R&&beta>0n))throw Error("single pole scales");
   const H=2n*(s-R)+beta,N=(2n*z-p-R)*H-2n*(s-R)**2n;
   if(N<=0n)throw Error("single pole margin");
   if(N/H<minMargin)minMargin=N/H;
   count++;
  }
 }
}
console.log({singlePoleEndpoints:count,minMargin:Number(minMargin)/Number(Q)});
})();
