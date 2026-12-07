// Erdős dot 2, #145. Exact continuous sector certificate for comparison 4.015.
// Degree-six constant-D component, four nearby roots, separation w-a at
// least .0001, and w at least .04. The proved seventh-jet cap forces a<.13. Cases w<=.04
// use check_4015_four_root_two_slow.js independently.
// The seventh jet removes a from the root-sum cap; flags may retain three poles.
// Floating methods propose orders. Every accepted box tests 64 exact vertices.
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

const eps=.00001,mu=.000005,min=Math.min,max=Math.max;
const methods=[];
for(let k=1;k<=3;k++)for(let mask=0;mask<1<<(k-1);mask++){
 const G=[];let j=0;
 for(let i=0;i<k;i++)if((mask>>i&1)||i===k-1){G.push([j,i]);j=i+1;}
 for(const W of [0,1,2])for(const stage of [0,1])if(!(k===1&&W!==0)&&!(stage&&G[0][1]>1))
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
 G.length===2 ? quadratic(F,V[0],V[1],C[0][0]/2,C[0][1],C[1][1]/2) : quad3(F,V,C);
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
 [[-1,-7,1,1,1,0],7*60-Q],
 [[0,0,0,0,-1,1],-1200],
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
 const delta=K-2n*kk,M=K*(z+m)-v-E+2n*S;
 if(delta===0n&&M>=0n)return false;
 const R=mx(r[k]+e,delta===0n?0n:M/delta+e,(2n*S+K*m)/(K+1n-2n*kk)+e);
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
 const weights=G.map(([f,g],a)=>W===0?(a===0?12n:0n):W===1?12n*BigInt(g-f+1)/kk:(a===G.length-1?12n:0n));
 const J=G.map(([i,j],t)=>G.reduce((a,[f,g],n)=>a+weights[n]*mn(r[j],r[g]),0n)+weights[t]*B[t]/(2n*BigInt(j-i+1)));
 if(B.some(x=>x<=0n)||J.some(x=>x<=12n*R))return false;
 const F=2n*z-p-R;
 const M0=r0.map((t,i)=>r0.map((u,j)=>i===j?12n*t+J[i]+6n*B[i]/BigInt(G[i][1]-G[i][0]+1)-24n*R:12n*mn(t,u)+mn(J[i],J[j])-24n*R));
 const V=r0.map(t=>24n*(R-t));
 while(V.length<3){for(const row of M0)row.push(0n);M0.push(Array(V.length+1).fill(0n));V.push(0n);}
 return onSimplex(12n*F,V,M0);
}
function recurse(){
 let leaves=0,dead=0,visits=0,depth=0;
 const stats={},cut=[0,900000,960000,1080000,1200000,1320000,1500000,1560000];
 const stack=cut.slice(1).map((a,i)=>[[1932120,1932060,0,0,480000,cut[i]],[1950960,2130000,2130000,2130000,2130000,a],0]);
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
 let total=0;
 for(const h of [92741760n*S,93646080n*S]){
  const v=Q-h,p=403n*h/300n+576n*S,Z=(4n*Q+6n*p+4n*h)/34n+mu;
  if(!(4n*Z<v&&v<5n*Z))throw Error("12-column terminal ordering");
  for(const z of [h-mu,Z]){
   const T=2n*z-p-57600n*S,I=7n*(z+mu)-v;
   if(!(100n*I<39n*Q&&8n*(z+mu)-v<4n*z))throw Error('outer exponent cap');
   if((4n*I)%3n)throw Error('scale');
   const E=4n*I/3n;
   if(T<=0n||z<=T||8n*T<=2n*E+7n*mu||v-E<=7n*(z-T)+7n*mu)throw Error("zero-free");
   total++;
  }
 }
 console.log({zeroFreeEndpoints:total});
})();
