// Erdős dot 2, #145. Four roots, constant D, A6 != 0, comparison 4.015.
// Partial sector: h in [.16101,.16258], the third clipped exponent w <= .04.
// Float scores propose a fixed radius order and flag orders. Acceptance
// requires all 64 exact corner checks for the same choices.
"use strict";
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
const eps=.00001,mu=.000005,min=Math.min,max=Math.max;
const methods=[];
for(let k=1;k<=2;k++)for(let mask=0;mask<1<<(k-1);mask++){
 const G=[];let j=0;
 for(let i=0;i<k;i++)if((mask>>i&1)||i===k-1){G.push([j,i]);j=i+1;}
 for(const W of [0,1,2])for(const stage of [0,1])if(!(k===1&&W!==0))
  methods.push({k,G,W,stage});
}
function geom(h,z,s,u,w,a,mode){
 const r=[s,u,w,a],v=1-h,p=403*h/300+1e-6,E=r.reduce((x,y)=>x+y),{k,G,W,stage}=mode,S=r.slice(k).reduce((x,y)=>x+y,0);
 let ro=Infinity,L=-1;
 for(let i=6;i<=8;i++){
  const denom=i-2*k, margin=v+E-i*(z+mu)-2*S;
  if(denom===0&&margin<=0)continue;
  const R=max(r[k]+eps,denom===0?0:-margin/denom+eps,(2*S+i*mu)/(i+1-2*k)+eps);
  if(R<ro){ro=R;L=i;}
 }
 if(ro>=r[k-1]||(!stage&&z-s<=eps))return {g:-1};
 for(let i=0;i<G.length-1;i++)if(r[G[i][1]]-r[G[i+1][0]]<=eps)return {g:-1};
 const order=[],D=r.map((t,i)=>(i+1)*t+r.slice(i+1).reduce((a,b)=>a+b,0)),b=[],R=ro;
 for(const [i,j] of G){let beta=-1,K=-1;
  for(let K0=6;K0<=8;K0++){const B=t=>min(v+E-K0*(z-r[t]),(K0+1)*r[t])-2*D[t]-(K0+4)*mu;
  const m=stage&&i===0&&j>0?B(j):min(B(i),B(j));if(m>beta){beta=m;K=K0;}}
  order.push(K);b.push(beta);
 }
 if(stage)b[0]-=G[0][1]>0?2*(s-u+2*mu):2*(z-s+mu);
 const radii=G.map(([i,j],t)=>t===0&&stage?z:r[i]);
 const J=G.map(([i,j],t)=>{
  const n=j-i+1;
  const weights=G.map(([f,g],a)=>W===0?(a===0?1:0):W===1?(g-f+1)/k:(a===G.length-1?1:0));
  return G.reduce((acc,[f,g],a)=>acc+weights[a]*min(r[j],r[g]),0)+weights[t]*b[t]/(2*n);
 });
 if(b.some(y=>y<=0)||J.some(y=>y<=R))return {g:-1};
 const C=radii.map((t,i)=>radii.map((u,j)=>i===j?t+J[i]+b[i]/(2*(G[i][1]-G[i][0]+1))-2*R:min(t,u)+min(J[i],J[j])-2*R));
 const V=radii.map(t=>2*(R-t));for(let i=G.length;i<3;i++){V.push(-10000);for(let l of C)l.push(20000);C.push(Array.from({length:3},()=>20000));}
 const F=2*z-p-R;
 const g0=G.length===1 ? F-(radii[0]-R)**2/(radii[0]/2+J[0]/2-R+b[0]/(4*(G[0][1]-G[0][0]+1))) : 
 G.length===2 ? quadratic(F,V[0],V[1],C[0][0]/2,C[0][1],C[1][1]/2) : -1;
 const g=min(g0,r[k-1]-R, ...b,...J.map(x=>x-R));
 return {g,L,order,R,b,J};
}

const Q=12000000, D=5040000n;
const coeff=[
 [[1,-1,0,0,0,0],60],
 [[-1206,3400,0,0,0,0],400*Q+7200+3400*60],
 [[-403,600,-300,0,0,0],300*(12+1200)],
 [[0,-1,1,0,0,0],0],
 [[0,0,-1,1,0,0],0],
 [[0,0,0,-1,1,0],0],
 [[0,0,0,0,-1,1],0],
 [[-1,-8,1,1,1,1],8*60-Q],
];
function tighten(lo,hi){
 for(let k=0;k<3;k++){
  let ch=false;
  for(const [A,b] of coeff){
   const t=A.reduce((y,x,i)=>y+x*(x>0?lo[i]:hi[i]),0);
   if(t>b)return false;
   for(let i=0;i<6;i++)if(A[i]>0){const u=lo[i]+Math.ceil((b-t)/A[i]);if(u<hi[i]){hi[i]=u;ch=true;}}
    else if(A[i]<0){const l=hi[i]+Math.floor((b-t)/A[i]);if(l>lo[i]){lo[i]=l;ch=true;}}
  }
  if(!ch)break;
 }
 return true;
}
function exact(t,mode,L,order){
 const Qe=BigInt(Q)*D,m=60n*D,e=120n*D;
 const [h,z,...r]=t.map(x=>BigInt(x)*D),v=Qe-h,p=403n*h/300n+12n*D;
 const {k,G,W,stage}=mode,K=BigInt(L),kk=BigInt(k),E=r.reduce((a,b)=>a+b,0n),S=r.slice(k).reduce((a,b)=>a+b,0n);
 const mn=(...x)=>x.reduce((a,b)=>a<b?a:b),mx=(...x)=>x.reduce((a,b)=>a>b?a:b);
 const R=mx(r[k]+e,(K*(z+m)-v-E+2n*S)/(K-2n*kk)+e,(2n*S+K*m)/(K+1n-2n*kk)+e);
 if(R>=r[k-1]||(!stage&&z-r[0]<=e))return false;
 if(!((K-2n*kk)*R>K*(z+m)-v-E+2n*S&&(K+1n-2n*kk)*R>2n*S+K*m))return false;
 for(let i=0;i<G.length-1;i++)if(r[G[i][1]]-r[G[i+1][0]]<=e)return false;
 const dd=r.map((t,i)=>BigInt(i+1)*t+r.slice(i+1).reduce((a,b)=>a+b,0n));
 const B=[];
 for(const [idx,[i,j]] of G.entries()){
  const K=BigInt(order[idx]);
  const c=t=>mn(v+E-K*(z-r[t]),(K+1n)*r[t])-2n*dd[t]-(K+4n)*m;
  B.push(stage&&i===0&&j>0?c(j):mn(c(i),c(j)));
 }
 if(stage)B[0]-=G[0][1]>0?2n*(r[0]-r[1]+2n*m):2n*(z-r[0]+m);
 const r0=G.map(([i,j],t)=>t===0&&stage?z:r[i]);
 const weights=G.map(([f,g],a)=>W===0?(a===0?4n:0n):W===1?4n*BigInt(g-f+1)/kk:(a===G.length-1?4n:0n));
 const J=G.map(([i,j],t)=>G.reduce((a,[f,g],n)=>a+weights[n]*mn(r[j],r[g]),0n)+weights[t]*B[t]/(2n*BigInt(j-i+1)));
 if(B.some(x=>x<=0n)||J.some(x=>x<=4n*R))return false;
 const F=2n*z-p-R;
 const diag=(i)=>4n*r0[i]+J[i]+2n*B[i]/BigInt(G[i][1]-G[i][0]+1)-8n*R;
 if(G.length===1){const H=diag(0);return H>0n&&F*H>8n*(r0[0]-R)**2n;}
 const C00=diag(0),C11=diag(1),C01=8n*mn(r0[0],r0[1])+2n*mn(J[0],J[1])-16n*R;
 const A0=16n*(R-r0[0]),A1=16n*(R-r0[1]),F0=8n*F;
 let pass=true;
 const test=(x,y,d)=>{
  if(d<0n){x=-x;y=-y;d=-d;}
  if(d>0n&&x>=0n&&y>=0n&&x+y<=d&&F0*d*d+(A0*x+A1*y)*d+C00*x*x+C01*x*y+C11*y*y<=0n)pass=false;
 };
 test(0n,0n,1n);test(1n,0n,1n);test(0n,1n,1n);
 test(-A0,0n,2n*C00);test(0n,-A1,2n*C11);
 const d=2n*(C00-C01+C11),x=-A0+A1-C01+2n*C11;
 test(x,d-x,d);
 test(-2n*C11*A0+C01*A1,-2n*C00*A1+C01*A0,4n*C00*C11-C01*C01);
 return pass;
}
function recurse(){
 let leaves=0,dead=0,visits=0,depth=0;
 const stats={},stack=[[[1932120,1932060,0,0,0,0],[1950960,2130000,2130000,2130000,480000,480000],0]];
 while(stack.length){
  const [lo,hi,d]=stack.pop();depth=max(d,depth);
  if(++visits>100000)throw Error("visit limit "+JSON.stringify({dead,leaves,visits,depth}));
  if(!tighten(lo,hi)){dead++;continue;}
  const mid=lo.map((x,i)=>(x+hi[i])/(2*Q));
  const picks=methods.map((m,i)=>[geom(...mid,m),i]).filter(([x])=>x.g>0).sort(([a],[b])=>b.g-a.g);
  let solved=false;
  for(const [{L,order},i] of picks){
   let pass=true;for(let m=0;m<64;m++){
    const t=lo.map((x,j)=>m>>j&1?hi[j]:x);
    if(!exact(t,methods[i],L,order)){pass=false;break;}
   }
   if(pass){leaves++;stats[i]=(stats[i]??0)+1;solved=true;break;}
  }
  if(solved)continue;
  let j=0;const w=[1,2,1,1,.8,.8];
  for(let i=1;i<6;i++)if(w[i]*(hi[i]-lo[i])>w[j]*(hi[j]-lo[j]))j=i;
  let m=Math.floor((lo[j]+hi[j])/2);
  if(m<=lo[j]||m>=hi[j])throw Error(JSON.stringify({lo,hi,leaves,dead,visits,depth,picks}));
  const l=lo.slice(),r=hi.slice();l[j]=m;r[j]=m;stack.push([l,hi,d+1],[lo,r,d+1]);
 }
 return {leaves,dead,visits,depth,stats};
}
console.log(recurse());

;(()=>{
 const S=244800n,Q=576000000n*S,mu=2880n*S;
 const slow=46080000n*S; // w+a <= .08 on the certified sector
 let total=0;
 for(const h of [92741760n*S,93646080n*S]){
  const v=Q-h,p=403n*h/300n+576n*S,Z=(4n*Q+6n*p+4n*h)/34n+mu;
  if(!(4n*Z<v&&v<5n*Z))throw Error("12-column terminal ordering");
  for(const z of [h-mu,Z]){
   const T=2n*z-p-57600n*S,E=2n*T+slow;
   if(T<=0n||z<=T||8n*T<=2n*E+7n*mu||v-E<=7n*(z-T)+7n*mu)throw Error("zero-free");
   total++;
  }
 }
 console.log({zeroFreeEndpoints:total});
})();
