// Erdős dot 2, #145. Exact 4.005 replays for the lower constant-D band.
// These are partial inputs, not a full moment theorem or independent review.
// Switched to the widened p strip on .157562 <= h <= .16258.
// Cubic rectangular fallback uses .1637-.45(h-.15789); its four-root and
// root-free (R=.1175) enclosures follow below. The degree-four, five,
// and six radius budgets shift up .0004 from 4.003; the special square
// degree-six precision budgets shift up .0002. Contours for those latter
// degree-four and power cases still require widening and replay.

;(()=>{
// Input: disc5_three_roots
// Erdős #145, comparison 4.005: degree-five triple cover.
// The widened run envelopes p <= 4h/3 + .000543, .157562 <= h <= .16258.
// This is a constituent strip check, not a higher-moment proof.
// Draft full power-four band: at most three clipped slope roots.
function certifyBand(full){
const pn=full?4:3913,pd=full?3:3000,H0=full?1890744:1930087,hi0=full?2136000:2110000;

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
 const p=pn*h/pd+(full?.000543:.000001),v=1-h,E=s+u+w,b=u+w,d=s-u;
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
 [[-(7*pn+2*pd),16*pd,0,0,0],pd*Q+7*pd*(full?6516:12)+16*pd*600],
 [[-pn,2*pd,-pd,0,0],pd*(12+1200)],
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
 const d=12000n, q=BigInt(Q)*d, m=600n*d, e=1200n*d;
 const [h,z,s,u,w]=t.map(x=>BigInt(x)*d);
 const [ki,k1,k2]=methods[method],K1=BigInt(k1),K2=BigInt(k2);
 const v=q-h,p=BigInt(pn)*h/BigInt(pd)+(full?6516n:12n)*d,E=s+u+w,b=u+w,D=s-u;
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
let count=0,dead=0, leaves=0, visits=0, depth=0, least=1, kinds=new Array(methods.length).fill(0);let stack=[[[H0,H0-600,0,0,0],[1950960,hi0,hi0,hi0,hi0],0]],fail;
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
return result;
}
console.log({narrow:certifyBand(false),widened4005:certifyBand(true)});


})();

;(()=>{
// Input: disc6_three_roots
// Erdős #145, comparison 4.005: degree-six triple cover with the short raw stop.
// The widened run envelopes p <= 4h/3 + .000543, .157562 <= h <= .16258.
// This is a constituent strip check, not a higher-moment proof.
// Draft full power-four band: at most three clipped slope roots.
// Node: exact covering certificate for the separated three-root case in (6,3,0).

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
 const p=4*h/3+.000543,v=1-h,E=s+u+w,b=u+w,d=s-u;
 if(kind===0){const R=2*z-p-e;return min(R-s,8*R-2*E-7*mu,v-E-7*(z-R)-7*mu,z-R);}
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

 if(kind===6){
   const R=e+6*mu;
   const B=(r,d,k)=>min(v+E-k*(z-r),(k+1)*r)-2*d-(k+4)*mu;
   const out=2*u+w;
    const r=[s,u,w], D=[E,out,3*w], b=r.map((t,i)=>B(t,D[i],[K1,K2,K3][i])), J=D.map((t,i)=>t/3+b[i]/6);
    const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+b[i]/2-2*R:min(t,u)+min(J[i],J[j])-2*R));
    const M=min(w-R,s-u-e,u-w-e,z-s-e,...b,...J.map(j=>j-R),v+E-6*(z+mu));
    return M>0?min(M,quad3(2*z-p-R,r.map(t=>2*(R-t)),A)):M;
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
const methods=[[0,0,0],[1,6,0],[1,7,0],[1,8,0],[4,6,0]];
for(let a=6;a<=8;a++){methods.push([3,a,0]);
for(let b=6;b<=8;b++){methods.push([2,a,b],[5,a,b]);for(let c=6;c<=8;c++) methods.push([6,a,b,c]);}}

// Float scores only choose a heuristic subdivision/method; every accepted box
// has all 32 vertices verified in exact BigInt arithmetic by exact().
// Domain variables in order: h, z, s, u, w. Bounds are outward-rounded.
const Q=12000000, coeff=[
 [[1,-1,0,0,0],600],
 [[-12,34,0,0,0],4*Q+6*6516+34*600],
 [[-4,6,-3,0,0],3*(12+1200)],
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
 const d=12000n, q=BigInt(Q)*d, m=600n*d, e=1200n*d;
 const [h,z,s,u,w]=t.map(x=>BigInt(x)*d);
 const [ki,k1,k2,k3]=methods[method],K1=BigInt(k1),K2=BigInt(k2),K3=BigInt(k3??0);
 const v=q-h,p=4n*h/3n+6516n*d,E=s+u+w,b=u+w,D=s-u;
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
let count=0,dead=0, leaves=0, visits=0, depth=0, least=1, kinds=new Array(methods.length).fill(0);let stack=[[[1890744,1890144,0,0,0],[1950960,2136000,2136000,2136000,2136000],0]],fail;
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


for(const H of [1890744n,1950960n]){
 const q=48n*BigInt(Q),h=48n*H,m=28800n,v=q-h,p=64n*H+312768n;
 const top=(4n*q+6n*p+4n*h)/34n+m+1n;
 if(!(48n*2136000n>=top&&4n*top<v&&v<5n*top))throw Error("terminal");
 for(const z of [h-m,top]){
  const R=2n*z-p-57600n,E=7n*(z+m)-v;
  if(!(8n*R-2n*E-7n*m>0n&&v-E-7n*(z-R)-7n*m>0n&&z>R))throw Error("root-free endpoint");
 }
}
const result=recurse(2500000);
if(result.fail || result.leaves===0)throw Error(JSON.stringify(result));
console.log(result);


})();

;(()=>{
// Input: disc5_boundaries
// Erdős #145, comparison 4.005: degree-five boundary cover.
// The widened run envelopes p <= 4h/3 + .000543, .157562 <= h <= .16258.
// This is a constituent strip check, not a higher-moment proof.
const R=480000000000n,mu=24000000n,e=480000000n,e2=48000000n,ka=480000n;
const rootMargins=[];
for(const full of [false,true]){
let least=1;
for(const h of [full?75629760000n:76756800000n,78038400000n]){
 const v=R-h,p=(full?4n*h/3n:197n*h/150n)+(full?260640000n:ka),raw=3n*R+7n*p-2n*v;
 if(raw%16n!==0n)throw Error("raw");
 const top=raw/16n+mu;
 if(!(4n*top<v&&v<5n*top))throw Error("terminal");
 for(const z of [h-mu,top]){
  const T=2n*z-p-e,T2=2n*z-p-e2,E=6n*(z+mu)-v,E2=7n*(z+mu)-v;
  if(!(2n*T>E && T<z && T2<z && 6n*T-2n*E>5n*mu && v-E-5n*(z-T)>5n*mu &&
       7n*T2-2n*E2>6n*mu&&v-E2-6n*(z-T2)>6n*mu))throw Error("zero-free");
  for(const s of [T,z]){
   const b=E>s?E-s:0n,rho=[e,b+e,(5n*z-v-s+b+2n)/3n+e].reduce((a,b)=>a>b?a:b);
   const x=v-5n*(z-s),y=6n*s-E,beta=(x<y?x:y)-E-7n*mu,H=2n*(s-rho)+beta;
   if(!(rho<s&&beta>0n&&5n*z-v-s+b-3n*rho+5n*mu<0n))throw Error("pole scale");
   const M=(2n*z-p-rho)*H-2n*(s-rho)**2n;
   if(M<=0n)throw Error("pole margin");
   least=Math.min(least,Number(M)/Number(R*H));
  }
 }
}
rootMargins.push(least);
}

console.log(rootMargins);
})();

;(()=>{
// Input: disc02
// Exact six-dimensional cover for the four-root case with nonconstant linear D.
// Run: node check_cap_631_four_root_cover.js
function simplex(F,L,A){
 let best=F;
 for(let m=1;m<(1<<A.length);m++){
  let I=Array.from({length:A.length},(_,i)=>i).filter(i=>m>>i&1);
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

function onSimplex(F,L,A){
 if(L.length===1){
   const a=A[0][0],b=L[0];
   return F>0n && 2n*(F+b)+a>0n && (a<=0n || b>=0n || -b>=a || 2n*F*a>b*b);
 }
 if(L.length===2){
   const [l,m]=L,[a,b]=A[0],c=A[1][1];
   let ok=true;
   const check=(x,y,d)=>{
    if(d<0n){x=-x;y=-y;d=-d;}
    if(d>0n&&x>=0n&&y>=0n&&x+y<=d)
      if(2n*(F*d*d+(l*x+m*y)*d)+a*x*x+2n*b*x*y+c*y*y<=0n)ok=false;
   };
   check(0n,0n,1n);check(1n,0n,1n);check(0n,1n,1n);
   check(-l,0n,a);check(0n,-m,c);
   const d=a-2n*b+c,x=-l+m-b+c;
   check(x,d-x,d);check(-c*l+b*m,-a*m+b*l,a*c-b*b);
   return ok;
 }

 let pass=true;
 const check=(n,d)=>{
   if(d<0n){d=-d;n=n.map(x=>-x)}
   if(d===0n||n.some(x=>x<0n)||n.reduce((a,b)=>a+b,0n)>d)return;

   let val=2n*F*d*d;
   for(let i=0;i<A.length;i++){
    val+=2n*L[i]*n[i]*d;
    for(let j=0;j<A.length;j++)val+=A[i][j]*n[i]*n[j];
   }
   if(val<=0n)pass=false;
 };
 check(new Array(A.length).fill(0n),1n);
 for(let mask=1;mask<(1<<A.length);mask++){
  const I=Array.from({length:A.length},(_,i)=>i).filter(i=>mask>>i&1);
  for(const cap of [false,true]){
   let M=I.map(i=>[...I.map(j=>A[i][j]),...(cap?[1n]:[])]);
   let b=I.map(i=>-L[i]);
   if(cap){M.push([...I.map(()=>1n),0n]);b.push(1n)}
   const d=det(M),n=new Array(A.length).fill(0n);
   if(!d)continue; // A stationary flat on a face reaches some boundary face.
   I.forEach((i,k)=>n[i]=det(M.map((row,j)=>row.map((x,l)=>l===k?b[j]:x))));
   check(n,d);
  }
 }
 return pass;
}

const Q=12000000,mu=.00005,e=.0001,min=Math.min,max=Math.max;
function models(h,z,S){
 const p=4*h/3+.000543,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,q=a;
 let list=[[min(T-s,8*T-2*E-7*mu,v-E-7*(z-T)-7*mu,z-T),0,[]]];
 for(let k=1;k<=3;k++){
  const b=S.slice(k).reduce((x,y)=>x+y,0);
  let R=S[k]+e;
  if(k<3)R=max(R,(6*(z+mu)-v-E+2*b)/(6-2*k)+e,(2*b-q+6*mu)/(7-2*k)+e,(2*b+6*mu)/(8-2*k)+e);
  if(k===3){R=max(a+e,2*a-q+e);if(v+E-6*(z+mu)-2*a<=0)continue;}
  if(S[k-1]<=R)continue;
  for(let mask=0;mask<(1<<(k-1));mask++){
   if(Array.from({length:k-1},(_,i)=>i).some(i=>(mask>>i&1)&&S[i]-S[i+1]<=e))continue;
   let flags=[],l=0;for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){flags.push([l,i]);l=i+1;}
   let B=[],J=[],K=[],r=[],C=[];
   for(let [l,u] of flags){
    const d=i=>i*S[i]+S.slice(i).reduce((a,b)=>a+b,0),c=i=>i*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0);
    const bb=(i,n)=>{const t=S[i];return min(v+E-n*(z-t)-n*mu,n===6?min(7*t+q,8*t):(n+1)*t)-2*d(i)-8*mu;};
    const order=t=>[6,7,8].reduce((j,i)=>bb(t,i)>bb(t,j)?i:j);
    const K0=order(l),K1=order(u),b=min(bb(l,K0),bb(u,K1));
    K.push([l,u,K0,K1]);B.push(b);J.push(c(u)/k+b/(2*k));r.push(S[l]);C.push(u-l+1);
   }
   const possible=min(S[k-1]-R,...B,...J.map(j=>j-R),k===3?v+E-6*(z+mu)-2*a:1);
   if(possible<=0)continue;
   const F=2*z-p-R,L=r.map(t=>2*(R-t));
   const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+B[i]/(2*C[i])-2*R:min(t,u)+min(J[i],J[j])-2*R));
   list.push([min(possible,simplex(F,L,A)),k,K]);
  }
 }
 return list.sort((a,b)=>b[0]-a[0]);
}

function checkExact(X,k,K){
 const q=1200n*BigInt(Q),m=600n*1200n,e=1200n*1200n,kap=6516n*1200n;
 const [h,z,...S]=X.map(t=>600n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),s7=a;
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 if(!k){let R=2n*z-p-e;return min(R-s,8n*R-2n*E-7n*m,v-E-7n*(z-R)-7n*m,z-R)>0n;}
 const k0=BigInt(k),b=S.slice(k).reduce((a,b)=>a+b,0n);
 let R=S[k]+e;
 if(k<3)R=max(R,(6n*(z+m)-v-E+2n*b)/(6n-2n*k0)+e,(2n*b-s7+6n*m)/(7n-2n*k0)+e,(2n*b+6n*m)/(8n-2n*k0)+e);
 if(k===3){R=max(a+e,2n*a-s7+e);if(v+E-6n*(z+m)-2n*a<=0n)return false;}
 if(S[k-1]<=R)return false;
 const B=[],J=[],C=[],r=[];
 for(let [l,u,K0,K1] of K){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),c=i=>BigInt(i)*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0n);
  const bb=(i,n)=>{const t=S[i];return min(v+E-n*(z-t)-n*m,n===6n?min(7n*t+s7,8n*t):(n+1n)*t)-2n*d(i)-8n*m;};
  const b=min(bb(l,BigInt(K0)),bb(u,BigInt(K1)));
  // use a common scale of 12 for all simplex coefficients
  const j=12n*c(u)/k0+6n*b/k0;
  if(b<=0n||j<=12n*R)return false;
  B.push(b);J.push(j);r.push(S[l]);C.push(BigInt(u-l+1));
 }
 const F=12n*(2n*z-p-R),L=r.map(t=>24n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?12n*t+J[i]+6n*B[i]/C[i]-24n*R:12n*min(t,u)+min(J[i],J[j])-24n*R));
 return onSimplex(F,L,A);
}

const roots=([h,z,s,u,E,d])=>[h,z,s,u,(E-s-u+d)/2,(E-s-u-d)/2];
const coeff=[
 [[1,-1,0,0,0,0],600],
 [[-12,34,0,0,0,0],4*Q+6*6516+34*600],
 [[0,-1,1,0,0,0],0],
 [[0,0,-1,1,0,0],0],
 [[0,0,1,1,-1,1],0],
 [[0,0,-1,-3,1,1],0],
 [[-4,6,-3,0,0,0],3*(6516+2400)],
 [[-2,-12,0,0,1,0],24000-2*Q],
];
function tighten(lo,hi){
 for(let iter=0;iter<4;iter++){
  let changed=false;
  for (const [A,C] of coeff){
   let low=0;for(let i=0;i<6;i++)low+=A[i]*(A[i]>0?lo[i]:hi[i]);
   if(low>C)return false;
   for(let i=0;i<6;i++)if(A[i]>0){
    const u=lo[i]+Math.ceil((C-low)/A[i]);if(u<hi[i]){hi[i]=u;changed=true;}
   }else if(A[i]<0){
    const u=hi[i]+Math.floor((C-low)/A[i]);if(u>lo[i]){lo[i]=u;changed=true;}
   }
  }
  if(!changed)break;
 }
 return true;
}
function run(limit=25000){
 let visits=0,dead=0,leaves=0,depth=0,method=[0,0,0,0],fail=null,cornerChecks=0;
 let stack=[[[1890744,1890144,0,0,2580000,0],[1950960,2136000,2136000,2136000,6900000,2136000],0]];
 while(stack.length){
  if(++visits>limit){fail='visit limit';break;}
  const [lo,hi,d]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi)){dead++;continue;}
  const [h,z,...r]=roots(lo.map((x,i)=>(x+hi[i])/(2*Q)));
  const list=models(h,z,r);
  let found=false;
  for(const [score,k,K] of list){
   if(score<=0)continue;
   let pass=true;
   for(let c=0;c<64;c++){
    const T=lo.map((x,i)=>c>>i&1?hi[i]:x);
    cornerChecks++;
    if(!checkExact(roots(T),k,K)){pass=false;break;}
   }
   if(pass){found=true;leaves++;method[k]++;break;}
  }
  if(found)continue;
  let j=0;
  const weight=[1,3,1.5,1.5,1,1];
  for(let i=1;i<6;i++)if((hi[i]-lo[i])*weight[i]>(hi[j]-lo[j])*weight[j])j=i;
  const mid=Math.floor((lo[j]+hi[j])/2);
  if(mid<=lo[j]||mid>=hi[j]){fail={lo,hi,list};break;}
  const a=lo.slice(),b=hi.slice();a[j]=mid;b[j]=mid;
  stack.push([a,hi,d+1],[lo,b,d+1]);
 }
 return {visits,dead,leaves,depth,method,fail,cornerChecks};
}


const r=run(14000);if(r.fail||r.leaves===0)throw Error(JSON.stringify(r));console.log(r);

})();

;(()=>{
// Input: disc3
// Exact six-dimensional cover for the four-root case with nonconstant linear D.
// Run: node check_cap_631_four_root_cover.js
function simplex(F,L,A){
 let best=F;
 for(let m=1;m<(1<<A.length);m++){
  let I=Array.from({length:A.length},(_,i)=>i).filter(i=>m>>i&1);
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

function onSimplex(F,L,A){
 if(L.length===1){
   const a=A[0][0],b=L[0];
   return F>0n && 2n*(F+b)+a>0n && (a<=0n || b>=0n || -b>=a || 2n*F*a>b*b);
 }
 if(L.length===2){
   const [l,m]=L,[a,b]=A[0],c=A[1][1];
   let ok=true;
   const check=(x,y,d)=>{
    if(d<0n){x=-x;y=-y;d=-d;}
    if(d>0n&&x>=0n&&y>=0n&&x+y<=d)
      if(2n*(F*d*d+(l*x+m*y)*d)+a*x*x+2n*b*x*y+c*y*y<=0n)ok=false;
   };
   check(0n,0n,1n);check(1n,0n,1n);check(0n,1n,1n);
   check(-l,0n,a);check(0n,-m,c);
   const d=a-2n*b+c,x=-l+m-b+c;
   check(x,d-x,d);check(-c*l+b*m,-a*m+b*l,a*c-b*b);
   return ok;
 }

 let pass=true;
 const check=(n,d)=>{
   if(d<0n){d=-d;n=n.map(x=>-x)}
   if(d===0n||n.some(x=>x<0n)||n.reduce((a,b)=>a+b,0n)>d)return;

   let val=2n*F*d*d;
   for(let i=0;i<A.length;i++){
    val+=2n*L[i]*n[i]*d;
    for(let j=0;j<A.length;j++)val+=A[i][j]*n[i]*n[j];
   }
   if(val<=0n)pass=false;
 };
 check(new Array(A.length).fill(0n),1n);
 for(let mask=1;mask<(1<<A.length);mask++){
  const I=Array.from({length:A.length},(_,i)=>i).filter(i=>mask>>i&1);
  for(const cap of [false,true]){
   let M=I.map(i=>[...I.map(j=>A[i][j]),...(cap?[1n]:[])]);
   let b=I.map(i=>-L[i]);
   if(cap){M.push([...I.map(()=>1n),0n]);b.push(1n)}
   const d=det(M),n=new Array(A.length).fill(0n);
   if(!d)continue; // A stationary flat on a face reaches some boundary face.
   I.forEach((i,k)=>n[i]=det(M.map((row,j)=>row.map((x,l)=>l===k?b[j]:x))));
   check(n,d);
  }
 }
 return pass;
}

const Q=12000000,mu=.00005,e=.0001,min=Math.min,max=Math.max;
function models(h,z,S){
 const r0=.163702-.45*(h-.15789);const p=4*h/3+.000543,v=1-h,E=S.reduce((a,b)=>a+b),s=S[0],a=S[3],T=2*z-p-e,q=a;
 let list=[[min(T-s,8*T-2*E-7*mu,v-E-7*(r0-T)-7*mu,z-T),0,[]]];
 for(let k=1;k<=3;k++){
  const b=S.slice(k).reduce((x,y)=>x+y,0);
  let R=S[k]+e;
  if(k<3)R=max(R,(6*r0-v-E+2*b)/(6-2*k)+e,(2*b-q+6*mu)/(7-2*k)+e,(2*b+6*mu)/(8-2*k)+e);
  if(k===3){R=max(a+e,2*a-q+e);if(v+E-6*r0-2*a<=0)continue;}
  if(S[k-1]<=R)continue;
  for(let mask=0;mask<(1<<(k-1));mask++){
   if(Array.from({length:k-1},(_,i)=>i).some(i=>(mask>>i&1)&&S[i]-S[i+1]<=e))continue;
   let flags=[],l=0;for(let i=0;i<k;i++)if(i===k-1||(mask>>i&1)){flags.push([l,i]);l=i+1;}
   let B=[],J=[],K=[],r=[],C=[];
   for(let [l,u] of flags){
    const d=i=>i*S[i]+S.slice(i).reduce((a,b)=>a+b,0),c=i=>i*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0);
    const bb=(i,n)=>{const t=S[i];return min(v+E-n*(r0-t),n===6?min(7*t+q,8*t):(n+1)*t)-2*d(i)-8*mu;};
    const order=t=>[6,7,8].reduce((j,i)=>bb(t,i)>bb(t,j)?i:j);
    const K0=order(l),K1=order(u),b=min(bb(l,K0),bb(u,K1));
    K.push([l,u,K0,K1]);B.push(b);J.push(c(u)/k+b/(2*k));r.push(S[l]);C.push(u-l+1);
   }
   const possible=min(S[k-1]-R,...B,...J.map(j=>j-R),k===3?v+E-6*r0-2*a:1);
   if(possible<=0)continue;
   const F=2*z-p-R,L=r.map(t=>2*(R-t));
   const A=r.map((t,i)=>r.map((u,j)=>i===j?t+J[i]+B[i]/(2*C[i])-2*R:min(t,u)+min(J[i],J[j])-2*R));
   list.push([min(possible,simplex(F,L,A)),k,K]);
  }
 }
 return list.sort((a,b)=>b[0]-a[0]);
}

function checkExact(X,k,K){
 const q=1200n*BigInt(Q),m=600n*1200n,e=1200n*1200n,kap=6516n*1200n;
 const [h,z,...S]=X.map(t=>600n*BigInt(2*t)),s=S[0],a=S[3],p=4n*h/3n+kap,v=q-h;
 const E=S.reduce((a,b)=>a+b,0n),s7=a,r0=1964424n*1200n-45n*(h-1894680n*1200n)/100n;
 const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
 if(!k){let R=2n*z-p-e;return min(R-s,8n*R-2n*E-7n*m,v-E-7n*(r0-R)-7n*m,z-R)>0n;}
 const k0=BigInt(k),b=S.slice(k).reduce((a,b)=>a+b,0n);
 let R=S[k]+e;
 if(k<3)R=max(R,(6n*r0-v-E+2n*b)/(6n-2n*k0)+e,(2n*b-s7+6n*m)/(7n-2n*k0)+e,(2n*b+6n*m)/(8n-2n*k0)+e);
 if(k===3){R=max(a+e,2n*a-s7+e);if(v+E-6n*r0-2n*a<=0n)return false;}
 if(S[k-1]<=R)return false;
 const B=[],J=[],C=[],r=[];
 for(let [l,u,K0,K1] of K){
  if(l>0&&S[l-1]-S[l]<=e)return false;
  const d=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n),c=i=>BigInt(i)*S[i]+S.slice(i,k).reduce((a,b)=>a+b,0n);
  const bb=(i,n)=>{const t=S[i];return min(v+E-n*(r0-t),n===6n?min(7n*t+s7,8n*t):(n+1n)*t)-2n*d(i)-8n*m;};
  const b=min(bb(l,BigInt(K0)),bb(u,BigInt(K1)));
  // use a common scale of 12 for all simplex coefficients
  const j=12n*c(u)/k0+6n*b/k0;
  if(b<=0n||j<=12n*R)return false;
  B.push(b);J.push(j);r.push(S[l]);C.push(BigInt(u-l+1));
 }
 const F=12n*(2n*z-p-R),L=r.map(t=>24n*(R-t));
 const A=r.map((t,i)=>r.map((u,j)=>i===j?12n*t+J[i]+6n*B[i]/C[i]-24n*R:12n*min(t,u)+min(J[i],J[j])-24n*R));
 return onSimplex(F,L,A);
}

const roots=([h,z,s,u,E,d])=>[h,z,s,u,(E-s-u+d)/2,(E-s-u-d)/2];
const coeff=[
 [[1,-1,0,0,0,0],600],
 [[-12,34,0,0,0,0],4*Q+6*6516+34*600],
 [[0,-1,1,0,0,0],0],
 [[0,0,-1,1,0,0],0],
 [[0,0,1,1,-1,1],0],
 [[0,0,-1,-3,1,1],0],
 [[-4,6,-3,0,0,0],3*(6516+2400)],
 [[45,0,100,0,0,0],100*1964400+45*1894680],
 [[340,0,0,0,100,0],1200*1964424+540*1894680-200*Q+100*3600],
];
function tighten(lo,hi){
 for(let iter=0;iter<4;iter++){
  let changed=false;
  for (const [A,C] of coeff){
   let low=0;for(let i=0;i<6;i++)low+=A[i]*(A[i]>0?lo[i]:hi[i]);
   if(low>C)return false;
   for(let i=0;i<6;i++)if(A[i]>0){
    const u=lo[i]+Math.ceil((C-low)/A[i]);if(u<hi[i]){hi[i]=u;changed=true;}
   }else if(A[i]<0){
    const u=hi[i]+Math.floor((C-low)/A[i]);if(u>lo[i]){lo[i]=u;changed=true;}
   }
  }
  if(!changed)break;
 }
 return true;
}
function run(limit=25000){
 let visits=0,dead=0,leaves=0,depth=0,method=[0,0,0,0],fail=null,cornerChecks=0;
 let stack=[[[1890744,1890144,0,0,2580000,0],[1950960,2136000,2136000,2136000,6900000,2136000],0]];
 while(stack.length){
  if(++visits>limit){fail='visit limit';break;}
  const [lo,hi,d]=stack.pop();depth=max(depth,d);
  if(!tighten(lo,hi)){dead++;continue;}
  const [h,z,...r]=roots(lo.map((x,i)=>(x+hi[i])/(2*Q)));
  const list=models(h,z,r);
  let found=false;
  for(const [score,k,K] of list){
   if(score<=0)continue;
   let pass=true;
   for(let c=0;c<64;c++){
    const T=lo.map((x,i)=>c>>i&1?hi[i]:x);
    cornerChecks++;
    if(!checkExact(roots(T),k,K)){pass=false;break;}
   }
   if(pass){found=true;leaves++;method[k]++;break;}
  }
  if(found)continue;
  let j=0;
  const weight=[1,3,1.5,1.5,1,1];
  for(let i=1;i<6;i++)if((hi[i]-lo[i])*weight[i]>(hi[j]-lo[j])*weight[j])j=i;
  const mid=Math.floor((lo[j]+hi[j])/2);
  if(mid<=lo[j]||mid>=hi[j]){fail={lo,hi,list};break;}
  const a=lo.slice(),b=hi.slice();a[j]=mid;b[j]=mid;
  stack.push([a,hi,d+1],[lo,b,d+1]);
 }
 return {visits,dead,leaves,depth,method,fail,cornerChecks};
}


const r=run(5000);
if(r.fail||r.leaves===0)throw Error(JSON.stringify(r));
// High regime: check affine endpoints using a scale divisible by 100, 12.
const D=1200n,Qe=12000000n*D,me=600n*D,eps=1200n*D;
for(const H of [1890744n,1950960n]){
 const h=H*D,v=Qe-h,p=4n*h/3n+6516n*D,rp=1964424n*D-45n*(h-1894680n*D)/100n;
 const T=2n*(h-me)-p-eps,E3=4n*(7n*rp-v+2n*me);
 if(!(12n*(T-me)>E3 && 24n*T-2n*E3-21n*me>0n && 3n*v-E3-21n*(rp-T)-21n*me>0n &&
  v+645000n*D-5n*rp>3n*me && v-4n*rp>4n*me && 4n*rp+4n*me<v))
  throw Error("high-regime affine comparison");
}
console.log(r);

})();

;(()=>{
// Input: disc3_rectangular
// Rational rectangle check for the three-degree rectangular fallback.
"use strict";
const Q=1000000000n,H0=157562000n,H1=162580000n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const t=p=>p*(Q-2n*p);
let n=0,mins={};
for(let h=H0;h<H1;h+=5000n){
 const H=min(h+5000n,H1),rlo=(100n*163700000n-45n*(H-157890000n))/100n,rhi=ceil(100n*163700000n-45n*(h-157890000n),100n);
 const P0=Q-ceil(5010n*H,1000n)-1000n,P1=ceil(4010n*H,3000n)+1000n;
 for(let p=P0;p<P1;p+=10000n){
  const P=min(p+10000n,P1),g0=h-ceil(t(P),Q-H)-100n,g1=H-t(p)/(Q-h)-100n;
  const a0=p-rhi,a1=P-rlo;
  const j0=min(35980000n+175n*(h-157890000n)/100n,a0-20000n),j1=min(35980000n+ceil(175n*(H-157890000n),100n),a1-20000n);
  const k0=8n*g0-30000n,k1=8n*g1-30000n;
  const m={a:a0,j:j0,degree3:d3(g0,a1,j1),vol:3n*j0+k0-Q-4n*P+10n*rlo,b0:j0-Q+2n*p+4n*rlo,
   quadTarget:k0>=3n*a1&&k0>Q-2n*p-4n*rlo?Q:4n*a0-k1,quadRound:k0-a1,quadTail:k0-4n*P+5n*rlo,quadStrip:k0-4n*P-H+Q,cubicStrip:Q-H-4n*rhi};
  for(const [key,v] of Object.entries(m)){if(v<=0n)throw Error([key,h,H,p,P,v].map(String));mins[key]=key in mins?min(mins[key],v):v;}
  n++;
 }
}
function d3(g,a,j){return (g*(2n*a+j)-a*j)/Q;}
console.log({n,minScaled:Object.fromEntries(Object.entries(mins).map(([k,v])=>[k,String(v)]))});

})();

;(()=>{
// Input: height_and_root_free
// Stable root-free sheared determinant sector and two affine p bounds.
"use strict";
const D=6000000000000n,h0=157562000n;
for(const [H,useHeight] of [[h0,false],[159130000n,false],[159130000n,true],[162580000n,true]]){
 const h=H*6000n,p0=useHeight?(13n*h/4n-313812500n*6000n):D-5n*h-9762000000n,p1=4n*h/3n+3258000000n;
 const z=h-300000000n,v=D-h,R=117500000n*6000n,rp=163702000n*6000n-45n*(h-157890000n*6000n)/100n;
 const E=8n*rp-v,w1=v-7n*(rp-R),w2=8n*R-E,J=6n*(z-R);
 if(!(w1>E&&w2>E&&J>2n*(p1-R)&&J>D-2n*p0-3n*R&&J>D-2n*p0-w1&&J>D-2n*p0-w2))throw Error("root-free margin");
}
// Primitive height bound at p=(13/4)h - .3138125.
// Multiply the exponent L_A by 16 D^2 (1-h); evaluate its parabola.
const Q=1000000000n,eta=100n,low=157562000n,high=162580000n;
function poly(h){
 const p4=13n*h-1255250000n;
 return (48n*Q+36n*p4-832n*h+1264n*eta)*(Q-h)+24n*p4*(4n*Q-2n*p4);
}
const cc=poly(0n),aa=(poly(1n)+poly(-1n))/2n-cc,bb=(poly(1n)-poly(-1n))/2n;
if(!(aa<0n&&4n*aa*cc>bb*bb))throw Error("height maximum");
for(const h of [low,high]){
 const p4=13n*h-1255250000n,v=Q-h;
 const num=p4*(4n*Q-2n*p4)+16n*eta*v;
 if(!(5n*num<16n*v*v && 6n*num>16n*v*v))throw Error("height Taylor weights");
}
// 6t>v on the height line follows by concavity of 6*num-16v^2;
// 5t<v follows from p(1-2p)<=1/8 and v>=.8375.
console.log("root-free and global primitive-height comparisons passed");

})();

;(()=>{
// Input: dual_shear
// Widened order 4.005. The degree-four option uses an extra linear-error
// coordinate when the square-box budgets fail. Then j_R<a controls all
// three lower-coefficient errors without rounding any except the intercept.
// The surviving dual vector has zero coefficient on the added coordinate;
// its section covolume is O(X^(1+4p-10r-3j_R-k)). In the integer rectangle
// (x,Z) of exponents (a,j_R), degree at least four and constant coefficient
// of Z^2 imply a monomial x^4 or x^3 Z or a still larger weighted term.
// The Heath-Brown unequal-box exponent is at most a*j_R/(3a+j_R).
// This improves the radius cost near the bottom compared with forcing j>=a.
// For the six-degree-eligible square-leading branch see the separate budgets.
// Exact exponent checks for quartic-target dual shears on constant-D components.
"use strict";
const Q=1000000000n,H0=157562000n,H1=162580000n,P0=205000000n;
const ceil=(x,d)=>(x+d-1n)/d,min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const tnum=p=>p*(Q-2n*p);
for(const [m,R,S] of [[4n,158700000n,58n],[5n,155680000n,72n],[6n,152850000n,85n]]){
 let count=0,least=Q,rects=0;
 for(let h=H0;h<H1;h+=10000n){
  const H=min(h+10000n,H1),Pmax=ceil(4010n*H,3000n)+1000n,rlo=(100n*R-S*(H-157890000n))/100n,rhi=ceil(100n*R-S*(h-157890000n),100n);
  for(let p=Q-ceil(5010n*H,1000n)-1000n;p<Pmax;p+=20000n){
   const P=min(p+20000n,Pmax),tlo=tnum(p)/(Q-h)+100n,thi=ceil(tnum(P),Q-H)+100n;
   const glo=h-thi,ghi=H-tlo,alo=p-rhi,ahi=P-rlo;
   const jlo=m*glo-30000n,jhi=m*ghi-30000n,klo=8n*glo-30000n,khi=8n*ghi-30000n;
   const margins={
    A:alo,cubicRounding:jlo-ahi,quarticRounding:klo-ahi,cubicDenominator:jlo-(Q-2n*p-4n*rlo),reciprocal:6n*p-Q,
    quarticTail:klo-4n*P+5n*rlo,quarticStrip:klo-4n*P-H+Q,
    dualSection:2n*jlo+klo-(Q+3n*P-9n*rlo),cubicStrip:Q-H-4n*rhi};
   if(klo>=3n*ahi && klo>Q-2n*p-4n*rlo){/* round all coefficients after pinning the fourth */}
   else if(jlo>=2n*ahi && 2n*jlo>3n*ahi+(Q-2n*p-4n*rlo)){/* round quadratic, approximate cubic alone */}
   else if(2n*alo-jhi+180000n>0n && 4n*alo-khi>0n && margins.dualSection>360000n && margins.cubicRounding>180000n && margins.cubicDenominator>180000n){/* tighten j in the three-dimensional fallback */}
   else if(m===4n){
     const jl=min(4n*glo-160000n,alo-10000n),jh=min(4n*ghi-160000n,ahi-10000n);
     if(!(jl>0n&&jl>Q-2n*p-4n*rlo&&4n*alo>khi&&
          3n*jl+klo>Q+4n*P-10n*rlo&&ahi*jh<glo*(3n*ahi+jh)&&
          margins.A>0n&&margins.quarticRounding>0n&&margins.reciprocal>0n&&margins.quarticTail>0n&&margins.quarticStrip>0n&&margins.cubicStrip>0n))
       throw Error("no rectangular shear "+[h,H,p,P,jl,jh,3n*jl+klo-(Q+4n*P-10n*rlo),ahi*jh-glo*(3n*ahi+jh)]);
     count++;rects++;continue;
   }
   else throw Error('no shear at '+[m,h,H,p,P,2n*alo-jhi,4n*alo-khi].map(String));
   for(const [key,v] of Object.entries(margins)){if(v<=0n)throw Error(key+" "+[m,h,H,p,P,v].map(String));least=min(least,v);}
   count++;
  }
 }
 console.log({degree:Number(m),count,rects,minimumScaled:String(least)});
}

})();

;(()=>{
// Input: square_sextic_budgets
// Exact exponent checks for quartic-target dual shears on constant-D components.
"use strict";
const Q=1000000000n,H0=157562000n,H1=162580000n,P0=205000000n;
const ceil=(x,d)=>(x+d-1n)/d,min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const tnum=p=>p*(Q-2n*p);
for(const [m,R,S] of [[6n,152650000n,85n]]){
 for (const [off,pen] of [[0n,400000n],[2490000n,2800000n],[2990000n,7500000n],[3990000n,10000000n],[4990000n,14000000n]]){
 let count=0,least=Q,rects=0;
 for(let h=H0;h<H1;h+=10000n){
  const H=min(h+10000n,H1),Pmax=ceil(4010n*H,3000n)+1000n-off,rlo=(100n*R-S*(H-157890000n))/100n,rhi=ceil(100n*R-S*(h-157890000n),100n);
  for(let p=Q-ceil(5010n*H,1000n)-1000n;p<Pmax;p+=20000n){
   const P=min(p+20000n,Pmax),tlo=tnum(p)/(Q-h)+100n,thi=ceil(tnum(P),Q-H)+100n;
   const glo=h-thi,ghi=H-tlo,alo=p-rhi,ahi=P-rlo;
   const jlo=m*glo-pen,jhi=m*ghi-pen,klo=8n*glo-30000n,khi=8n*ghi-30000n;
   const margins={
    A:alo,cubicRounding:jlo-ahi,quarticRounding:klo-ahi,cubicDenominator:jlo-(Q-2n*p-4n*rlo),reciprocal:6n*p-Q,
    quarticTail:klo-4n*P+5n*rlo,quarticStrip:klo-4n*P-H+Q,
    dualSection:2n*jlo+klo-(Q+3n*P-9n*rlo),cubicStrip:Q-H-4n*rhi};
   if(klo>=3n*ahi && klo>Q-2n*p-4n*rlo){/* round all coefficients after pinning the fourth */}
   else if(jlo>=2n*ahi && 2n*jlo>3n*ahi+(Q-2n*p-4n*rlo)){/* round quadratic, approximate cubic alone */}
   else if(2n*alo-jhi+180000n>0n && 4n*alo-khi>0n && margins.dualSection>360000n && margins.cubicRounding>180000n && margins.cubicDenominator>180000n){/* tighten j in the three-dimensional fallback */}
   else if(m===4n){
     const jl=min(4n*glo-160000n,alo-10000n),jh=min(4n*ghi-160000n,ahi-10000n);
     if(!(jl>0n&&jl>Q-2n*p-4n*rlo&&4n*alo>khi&&
          3n*jl+klo>Q+4n*P-10n*rlo&&ahi*jh<glo*(3n*ahi+jh)&&
          margins.A>0n&&margins.quarticRounding>0n&&margins.reciprocal>0n&&margins.quarticTail>0n&&margins.quarticStrip>0n&&margins.cubicStrip>0n))
       throw Error("no rectangular shear "+[h,H,p,P,jl,jh,3n*jl+klo-(Q+4n*P-10n*rlo),ahi*jh-glo*(3n*ahi+jh)]);
     count++;rects++;continue;
   }
   else throw Error('no shear at '+[m,h,H,p,P,2n*alo-jhi,4n*alo-khi].map(String));
   for(const [key,v] of Object.entries(margins)){if(v<=0n)throw Error(key+" "+[m,h,H,p,P,v].map(String));least=min(least,v);}
   count++;
  }
 }
 console.log({degree:Number(m),count,off:String(off),pen:String(pen),minimumScaled:String(least)});
}

}
// Verify the outward-rounded chord lower bound used in the exponent polytopes.
const W=12000000n,H=1890744n;
const points=[2436000n,2472000n,2508000n,2544000n,2604000n];
for(const p of points){
 const f=p*(W-2n*p), y=f/(W-H);
 if(!(y*(W-H)<=f&&(y+1n)*(W-H)>f))throw Error("chord coefficient");
 if(1000n*f<169n*(W-H)**2n)throw Error("derivative bound");
}

})();
