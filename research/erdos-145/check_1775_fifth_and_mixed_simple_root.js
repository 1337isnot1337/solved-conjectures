// Erdős #145: exact fifth-jet closure and tuned mixed-quartic pole margins.
"use strict";
const Q=60000000,v=49350000,mu=3000,p=15870000,z0=10647000;
const zm=11313000,zp=11634000,B=n=>n*(n-1)/2;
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


function cost(m,n,sh) {
 let c=n*Q+(B(m)+B(n)-2*n)*p;
 if(sh)for(let j=0;j<n;j++)c+=Math.floor(j/3)*(Q-5*p);
 return c;
}
function loss(m,n,z,x,u,tune) {
 const a=Array.from({length:n},(_,j)=>{
  const r=Math.floor((j+1)/2)+1;
  const g=tune?Math.min(2*x,2*x+u-(6*z-v))-6*mu:-4*mu;
  return Array.from({length:n},(_,i)=>{
   const k=m+i;
   return Math.max(0,(k-j-3)*u,(k-j-3*r-1)*x+(2*r-1)*u-r*g);
  });
 });
 return assign(a);
}
function cscore(name,arr,scale=Q) {
 if(!arr.every(x=>Number.isSafeInteger(x)&&x>0))throw Error(name+" "+arr);
 console.log({name,checks:arr.length,margin:Math.min(...arr)/scale});
}
let fifth=[],sixth=[],gf=[],gs=[];
const U5=1500000,U6=8700000;
for(const z of [z0,zp]){
 const S=5*z-v+15600;
 if(!(2*U5<S&&S<z))throw Error("fifth polygon");
 for(const [x,u] of [[0,0],[S,0],[S-U5,U5],[U5,U5]]) 
 fifth.push(B(61)*z-cost(32,29,false)-loss(32,29,z,x,u,false));
}
const pad=18600;
const bz=(2*U6+v-pad)/6;
if(!Number.isSafeInteger(bz)||!(z0<bz&&bz<zm))throw Error("sixth breakpoint");
for(const z of [z0,bz,zm]){
 const T=6*z-v+pad;
 if(!(z<T&&T<z+U6&&U6<z))throw Error("sixth polygon");
 const pts=[[0,0],[z,0],[z,T-z]];
 if(2*U6<=T)pts.push([T-U6,U6],[U6,U6]);
 else pts.push([T/2,T/2]);
 for(const [x,u] of pts) {
  if(!Number.isSafeInteger(x)||!Number.isSafeInteger(u))throw Error("vertex integer");
  sixth.push(B(53)*z-cost(29,24,true)-loss(29,24,z,x,u,true));
 }
}
for(const [k,zt,m,n,sh,out] of [[5,zp,32,27,false,gf],[6,zm,29,24,true,gs]]){
 for(const z of [z0,zt])for(const s of [0,k*z-v+pad]){
  const g=5*(z+mu)-v,rr=Math.max(5*s+10*mu,2*(s+g));
  if(!(rr<10*(z-5*mu)))throw Error("generic disk separation");
  let sum=0;
  for(let j=0;j<n;j++){const i=m+n-1-j;sum+=Math.max(0,(i-j-6)*rr+10*s,(i-j-5)*rr+10*g);}
  out.push(10*(B(m+n)*z-cost(m,n,sh))-sum);
 }
}
cscore("fifth annular",fifth);cscore("sixth mixed annular",sixth);
cscore("fifth generic disk",gf,10*Q);cscore("sixth mixed generic disk",gs,10*Q);
