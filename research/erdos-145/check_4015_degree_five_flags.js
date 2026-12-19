// Erdős dot 2, #145. Exact h=.16101–.16597 replay at comparison 4.015.
// Only the degree-five constant-D component sector is covered, not every Case 2 configuration.
// Adapts check_cap_630_three_root_cover.js. Kinds 7,8 use pointwise nearest evaluation,
// kind 8 concentrates the monic multipliers on that pole; kind 9 groups the nearest pair.
// All box acceptance is in exact BigInt; floating evaluations select methods/boxes only.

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
function quad3(F,L,A){
 let best=F;
 for(let m=1;m<8;m++){
  let I=[0,1,2].filter(i=>m>>i&1);
  for(let edge=0;edge<2;edge++){
   let N=I.length+edge, mat=I.map(i=>[...I.map(j=>A[i][j]),...(edge?[1]:[]),-L[i]]);
   if(edge)mat.push([...I.map(()=>1),0,1]);
   let ok=true;
   for(let j=0;j<N;j++){
    let k=j;for(let l=j+1;l<N;l++)if(Math.abs(mat[l][j])>Math.abs(mat[k][j]))k=l;
    if(Math.abs(mat[k][j])<1e-10){ok=false;break;}
    [mat[k],mat[j]]=[mat[j],mat[k]];
    const p=mat[j][j];for(let l=j;l<=N;l++)mat[j][l]/=p;
    for(let i=0;i<N;i++)if(i!==j){let c=mat[i][j];for(let l=j;l<=N;l++)mat[i][l]-=c*mat[j][l];}
   }
   if(!ok)continue;
   const r=I.map((i,j)=>mat[j][N]);
   if(r.some(x=>x<0)||r.reduce((a,b)=>a+b,0)>1.00000001)continue;
   let g=F;
   for(let j=0;j<I.length;j++){g+=L[I[j]]*r[j];for(let k=0;k<I.length;k++)g+=A[I[j]][I[k]]*r[j]*r[k]/2;}
   best=Math.min(best,g);
  }
 }
 return best;
}


function det(A){if(!A.length)return 1n;return A[0].reduce((d,a,i)=>d+(i%2?-a:a)*det(A.slice(1).map(row=>row.filter((_,j)=>i!==j))),0n);}
const ok=(p,tag)=>{if(!p)throw Error(tag)};

function onSimplex(F,L,A){
 let pass=true;
 const check=(n,d)=>{
   if(d<0n){d=-d;n=n.map(x=>-x)}
   if(d===0n||n.some(x=>x<0n)||n.reduce((a,b)=>a+b,0n)>d)return;

   let val=2n*F*d*d;
   for(let i=0;i<3;i++){
    val+=2n*L[i]*n[i]*d;
    for(let j=0;j<3;j++)val+=A[i][j]*n[i]*n[j];
   }
   if(val<=0n)pass=false;
 };
 check([0n,0n,0n],1n);
 for(let mask=1;mask<8;mask++){
  const I=[0,1,2].filter(i=>mask>>i&1);
  for(const cap of [false,true]){
   let M=I.map(i=>[...I.map(j=>A[i][j]),...(cap?[1n]:[])]);
   let b=I.map(i=>-L[i]);
   if(cap){M.push([...I.map(()=>1n),0n]);b.push(1n)}
   const d=det(M),n=[0n,0n,0n];
   if(!d)continue; // A stationary flat on a face reaches some boundary face.
   I.forEach((i,k)=>n[i]=det(M.map((row,j)=>row.map((x,l)=>l===k?b[j]:x))));
   check(n,d);
  }
 }
 return pass;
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

 if(kind===6){
   const R=e+6*mu;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1)*r)-2*d-(k+4)*mu;
   const out=2*u+w;
    const r=[s,u,w], D=[E,out,3*w], b=r.map((t,i)=>B(t,D[i],[K1,K2,K3][i])), J=D.map((t,i)=>t/3+b[i]/6);
    const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+b[i]/2-2*R:min(t,u)+min(J[i],J[j])-2*R));
    const M=min(w-R,s-u-e,u-w-e,z-s-e,...b,...J.map(j=>j-R),v+E-6*(z+mu));
    return M>0?min(M,quad3(2*z-p-R,r.map(t=>2*(R-t)),A)):M;
 }
 if(kind===7){
   const R=e+6*mu;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1)*r)-2*d-(k+4)*mu;
   const out=2*u+w;
    const r=[s,u,w], D=[E,out,3*w], b=r.map((t,i)=>B(t,D[i],[K1,K2,K3][i])), J=D.map((t,i)=>t/3+b[i]/6);
    b[0]-=2*(z-s+mu);J[0]=D[0]/3+b[0]/6;r[0]=z;
    const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+b[i]/2-2*R:min(t,u)+min(J[i],J[j])-2*R));
    const M=min(w-R,s-u-e,u-w-e,...b,...J.map(j=>j-R),v+E-6*(z+mu));
    return M>0?min(M,quad3(2*z-p-R,r.map(t=>2*(R-t)),A)):M;
 }
 if(kind===8){
   const R=e+6*mu;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1)*r)-2*d-(k+4)*mu;
   const out=2*u+w;
    const r=[s,u,w], D=[E,out,3*w], b=r.map((t,i)=>B(t,D[i],[K1,K2,K3][i])), J=D.map((t,i)=>t/3+b[i]/6);
    b[0]-=2*(z-s+mu);J[0]=s+b[0]/2;J[1]=u;J[2]=w;r[0]=z;
    const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+b[i]/2-2*R:min(t,u)+min(J[i],J[j])-2*R));
    const M=min(w-R,s-u-e,u-w-e,...b,...J.map(j=>j-R),v+E-6*(z+mu));
    return M>0?min(M,quad3(2*z-p-R,r.map(t=>2*(R-t)),A)):M;
 }

 if(kind===9){
   const R=e+6*mu;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1)*r)-2*d-(k+4)*mu;
   const B1=min(B(s,E,K1),B(u,2*u+w,K1)),B2=B(w,3*w,K2);
   const J1=u+B1/4,J2=w;
   const M=min(w-R,u-w-e,z-s-e,B1,B2,J1-R,J2-R,v+E-6*(z+mu));
   return M>0?min(M,quadratic(2*z-p-R,2*(R-s),2*(R-w),s/2+J1/2+B1/8-R,w+min(J1,J2)-2*R,w/2+J2/2+B2/4-R)):M;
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
const methods=[[0,0,0],[1,5,0],[1,6,0],[1,7,0],[1,8,0],[4,6,0]];
for(let j=5;j<=8;j++){if(j>=6)methods.push([3,j,0]);
for(let k=5;k<=8;k++) methods.push([2,j,k],[5,j,k]);}
methods.push([6,6,6,6],[6,6,6,7],[6,6,7,6],[6,6,7,7],[6,7,6,6],[6,7,6,7],[6,7,7,6],[6,7,7,7]);
methods.push(...methods.filter(x=>x[0]===6).map(m=>[7,...m.slice(1)]));
methods.push([8,6,6,6],[8,7,7,7],[8,6,7,7],[8,7,6,6],[8,7,6,7],[9,6,6],[9,6,7],[9,7,6],[9,7,7]);

// Float scores only choose a heuristic subdivision/method; every accepted box
// has all 32 vertices verified in exact BigInt arithmetic by exact().
// Domain variables in order: h, z, s, u, w. Bounds are outward-rounded.
const Q=12000000, coeff=[
 [[1,-1,0,0,0],60],
 [[-10263,14400,0,0,0],900*Q+21*300*12+14400*60],
 [[-403,600,-300,0,0],300*(12+60)],
 [[0,-1,1,0,0],0],
 [[0,0,-1,1,0],0],
 [[0,0,0,-1,1],0],
 [[-1,-7,1,1,1],7*60-Q]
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
 if(ki===6){
   const R=e+6n*m;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1n)*r)-2n*d-(k+4n)*m;
   const out=2n*u+w,F=2n*z-p-R;
   if(!(w>R&&z-s>e&&v+E>6n*(z+m)))return false;
    if(!(s-u>e&&u-w>e))return false;
    const r=[s,u,w], D=[E,out,3n*w], Bv=r.map((t,i)=>B(t,D[i],[K1,K2,K3][i])), J=D.map((d,i)=>2n*d+Bv[i]);
    if(!Bv.every(b=>b>0n)||!J.every(j=>j>6n*R))return false;
    const A=r.map((t,i)=>r.map((u,j)=>i===j?6n*t+J[i]+3n*Bv[i]-12n*R:6n*min(t,u)+min(J[i],J[j])-12n*R));
    return onSimplex(6n*F,r.map(t=>12n*(R-t)),A);
 }
 if(ki===7){
   const R=e+6n*m;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1n)*r)-2n*d-(k+4n)*m;
   const out=2n*u+w,F=2n*z-p-R;
   if(!(w>R&&v+E>6n*(z+m)))return false;
    if(!(s-u>e&&u-w>e))return false;
    const r=[s,u,w], D=[E,out,3n*w], Bv=r.map((t,i)=>B(t,D[i],[K1,K2,K3][i])), J=D.map((d,i)=>2n*d+Bv[i]);
    Bv[0]-=2n*(z-s+m);J[0]=2n*D[0]+Bv[0];r[0]=z;
    if(!Bv.every(b=>b>0n)||!J.every(j=>j>6n*R))return false;
    const A=r.map((t,i)=>r.map((u,j)=>i===j?6n*t+J[i]+3n*Bv[i]-12n*R:6n*min(t,u)+min(J[i],J[j])-12n*R));
    return onSimplex(6n*F,r.map(t=>12n*(R-t)),A);
 }
 if(ki===8){
   const R=e+6n*m;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1n)*r)-2n*d-(k+4n)*m;
   const out=2n*u+w,F=2n*z-p-R;
   if(!(w>R&&v+E>6n*(z+m)))return false;
    if(!(s-u>e&&u-w>e))return false;
    const r=[s,u,w], D=[E,out,3n*w], Bv=r.map((t,i)=>B(t,D[i],[K1,K2,K3][i])), J=D.map((d,i)=>2n*d+Bv[i]);
    Bv[0]-=2n*(z-s+m);J[0]=6n*s+3n*Bv[0];J[1]=6n*u;J[2]=6n*w;r[0]=z;
    if(!Bv.every(b=>b>0n)||!J.every(j=>j>6n*R))return false;
    const A=r.map((t,i)=>r.map((u,j)=>i===j?6n*t+J[i]+3n*Bv[i]-12n*R:6n*min(t,u)+min(J[i],J[j])-12n*R));
    return onSimplex(6n*F,r.map(t=>12n*(R-t)),A);
 }

 if(ki===9){
   const R=e+6n*m;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1n)*r)-2n*d-(k+4n)*m;
   const B1=min(B(s,E,K1),B(u,2n*u+w,K1)),B2=B(w,3n*w,K2);
   const J1=4n*u+B1,J2=4n*w;
   if(min(w-R,u-w-e,z-s-e,B1,B2,J1-4n*R,J2-4n*R,v+E-6n*(z+m))<=0n)return false;
   return bi(8n*(2n*z-p-R),16n*(R-s),16n*(R-w),4n*s+J1+B1-8n*R,8n*w+2n*min(J1,J2)-16n*R,4n*w+J2+2n*B2-8n*R);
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
function recurse(limit,atMostTwo=false,hlo=1950960,hhi=1991640){
let count=0,dead=0, leaves=0, visits=0, depth=0, least=1, kinds=new Array(methods.length).fill(0);let stack=[[[hlo,hlo-60,0,0,0],[hhi,2232000,2232000,2232000,atMostTwo?0:2232000],0]],fail;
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


for(const [hlo,hhi] of [[1950960,1991640],[1932120,1950960]]){
const result=recurse(700000,false,hlo,hhi);
if(result.fail || result.leaves===0)throw Error(JSON.stringify(result));
console.log({hlo,hhi,...result});
const savedCap=coeff.pop(); // with w=0 the bound E<=2z is automatic
const small=recurse(100000,true,hlo,hhi);
if(small.fail||small.leaves===0)throw Error(JSON.stringify(small));
console.log({atMostTwoRoots:small.leaves,depth:small.depth});
coeff.push(savedCap);
}


;(()=>{
const scale=14400n,Q=576000000n*scale,mu=2880n*scale,eps=576000n*scale;
let checks=0;
for(const h of [92741760n*scale,93646080n*scale,95598720n*scale]){
 const v=Q-h,p=403n*h/300n+576n*scale,raw=3n*Q+7n*p-2n*v;
 const top=raw/16n+mu;
 if(!(4n*top<v&&v<5n*top))throw Error("terminal raw order");checks++;
 for(const z of [h-mu,top]){
  const T=2n*z-p-2880n*scale,E=7n*(z+mu)-v,E4=6n*(z+mu)-v;
  if([7n*T-2n*E-6n*mu,v-E-6n*(z-T)-6n*mu,6n*T-2n*E4-5n*mu,v-E4-5n*(z-T)-5n*mu,T,z-T,2n*T-E4,8n*T-4n*z-7n*mu,v-2n*z-7n*(z-T)-7n*mu].some(x=>x<=0n))throw Error("zero-free");
  checks++;
  for(const s of [T,z]){
   const b=E4>s?E4-s:0n;
   const R=[eps,b+eps,(5n*z-v-s+b)/3n+eps].reduce((a,b)=>a>b?a:b);
   const beta=(v-5n*(z-s)<6n*s-E4?v-5n*(z-s):6n*s-E4)-E4-7n*mu;
   if(!(R<s&&R>b&&5n*z-v-s+b-3n*R+5n*mu<0n&&beta>0n))throw Error("four-root scales");
   const H=2n*(s-R)+beta,N=(2n*z-p-R)*H-2n*(s-R)**2n;
   if(100n*N<=Q*H)throw Error("four-root margin");
   checks++;
  }
 }
}
console.log({rawAndOuterEndpointChecks:checks});
})();
