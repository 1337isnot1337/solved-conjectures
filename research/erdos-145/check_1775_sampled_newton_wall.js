// Erdős #145: Newton divided-difference certificate for the tuned two-root wall.
"use strict";
const M=1024,Q=2000000*M*M;
const v=1645000*M*M,mu=100*M*M,u=900*M*M,p=529000*M*M,d=600000*M*M;
const m=14,n=12,B=k=>k*(k-1)/2,cost=n*Q+(B(m)+B(n)-2*n)*p;
function assign(a) {const n=a.length, u=Array(n+1).fill(0), v=u.slice(), p=u.slice(), way=u.slice();
for(let i=1;i<=n;i++){
 p[0]=i;let j0=0,minv=Array(n+1).fill(Infinity),used=Array(n+1).fill(false);
 do{used[j0]=true;let i0=p[j0],delta=Infinity,j1=0;
 for(let j=1;j<=n;j++)if(!used[j]){let cur=-a[i0-1][j-1]-u[i0]-v[j]; if(cur<minv[j]){minv[j]=cur;way[j]=j0;}if(minv[j]<delta){delta=minv[j];j1=j;}}
 for(let j=0;j<=n;j++)if(used[j]){u[p[j]]+=delta;v[j]-=delta;}else minv[j]-=delta;
 j0=j1;}while(p[j0]!==0);
 do{let j1=way[j0];p[j0]=p[j1];j0=j1;}while(j0);
}const primal=a.reduce((s,_,i)=>s+a[p[i+1]-1][i],0);
 const dual=-u.slice(1).reduce((s,x)=>s+x,0)-v.slice(1).reduce((s,x)=>s+x,0);
 if(!Number.isSafeInteger(dual)||primal!==dual||new Set(p.slice(1)).size!==n||
    a.some((row,i)=>row.some((x,j)=>!Number.isSafeInteger(x)||u[i+1]+v[j+1]>-x)))
   throw Error("matching dual certificate");
 return primal;
}

function xy(a,Z) {
 const T=6*Z-(1645000-620)*M;
 const x=a[1]*Z+a[2]*Z+a[3]*(T/2);
 const y=a[2]*(T-Z)+a[3]*(T/2);
 return [x,y];
}
function table(Z,a) {
 const z=Z*M,[x,y]=xy(a,Z);
 const G=t=>Math.min(2*t,t+x+y-(6*z-v))-6*mu;
 return Array.from({length:n},(_,j)=>{
 const j1=Math.min(j,Math.ceil(j/2)+(j%4===0||j%4===3?1:0)),j2=j-j1;
 const r1=1+Math.floor((j1+1)/2),r2=1+Math.floor((j2+1)/2);
 return Array.from({length:n},(_,i)=>{
 const k=m+i;let r=r1, A=Math.max(0,(k-j1-3*r-1)*x+(2*r-1-j2)*y+(2*r-1)*u-r*G(x)-(r-1)*d);
 for(r=r2;r<r1;r++)A=Math.max(A,(k-j-r-2)*y+(2*r-1)*u-r*G(y)-(r-1)*d);
 for(r=1;r<r2;r++)A=Math.max(A,(k-j+r-3)*u-(r-1)*d);
 return [A-k*z,Math.max(-k*z,k*mu-v-j1*x-j2*y)];
 });
 });
}
function upper(Z0,Z1,T) {
 const a=Array.from({length:n},()=>Array.from({length:n},()=>[-Infinity,-Infinity]));
 for(const z of [Z0,Z1])for(const t of T) {
  const q=table(z,t);
  for(let j=0;j<n;j++)for(let k=0;k<n;k++)for(let i=0;i<2;i++)
   a[j][k][i]=Math.max(a[j][k][i],q[j][k][i]);
 }
 const c=a.map(row=>row.map(v=>Math.min(...v)));
 return assign(c);
}
const unit=i=>Array.from({length:4},(_,j)=>i===j?M:0);
const tris=[[0,1,2],[0,2,3]].map(T=>T.map(unit));
let accepted=0,split=0,low=Infinity;
function certify(Z0,Z1,T,depth=0) {
 const U=upper(Z0,Z1,T), margin=B(m)*Z0*M-cost-U;
 if(!Number.isSafeInteger(margin))throw Error("integer bound");
 if(margin>0){accepted++;low=Math.min(margin,low);return;}
 if(depth>=35)throw Error(JSON.stringify({Z0,Z1,T,margin:margin/Q}));
 let A=0,C=1,long=0;
 for(let a=0;a<3;a++)for(let c=a+1;c<3;c++){
  const q=xy(T[a],Z0),r=xy(T[c],Z0),J=Math.max(Math.abs(q[0]-r[0]),Math.abs(q[1]-r[1]));
  if(J>long){A=a;C=c;long=J;}
 }
 split++;
 if(3*(Z1-Z0)*M>=long) {
  const Z=(Z0+Z1)/2;if(!Number.isSafeInteger(Z)||Z%(2)!==0)throw Error("z grid");
  certify(Z0,Z,T,depth+1);certify(Z,Z1,T,depth+1);
 } else {
  const h=T[A].map((x,i)=>(x+T[C][i])/2);
  if(!h.every(Number.isSafeInteger))throw Error("triangle grid");
  certify(Z0,Z1,T.map((r,j)=>j===A?h:r),depth+1);
  certify(Z0,Z1,T.map((r,j)=>j===C?h:r),depth+1);
 }
}
for(const T of tris)certify(354900*M,411000*M,T);
console.log(JSON.stringify({accepted,split,least:low/Q}));
