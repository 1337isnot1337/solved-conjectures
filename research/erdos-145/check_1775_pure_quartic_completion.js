// Erdős #145: exact support checks for the remaining pure quartic.
"use strict";
const Q=60000000,v=49350000,mu=3000,z0=10647000,zt=11634000;
const p=Q/4,B=n=>n*(n-1)/2, U=12300000;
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



function cost(m,n,p0){return n*Q+(B(m)+B(n)-2*n)*p0;}
function shearCheck(m,n){
 let slope=B(m)+B(n)-2*n;
 for(let w=2;w<=n+1;w++)slope-=8*Math.max(0,Math.floor(w/2)-1);
 if(m<n+1||slope>=0)throw Error("weight shear");
}
function simple(z,x,u){
 const m=32,n=30;
 const G=Math.min(2*x,2*x+u-(6*z-v))-6*mu;
 const a=Array.from({length:n},(_,j)=>{
  const r=Math.floor((j+1)/2)+1;
  return Array.from({length:n},(_,i)=>{
   const k=m+i;
   return Math.max(0,(k-j-3)*u/2,(k-j-3*r-1)*x+(2*r-1)*u-r*G);
  });
 });
 return B(m+n)*z-cost(m,n,p)-assign(a);
}
function two(z,x,y,u){
 const m=38,n=36;
 const a=Array.from({length:n},(_,j)=>{
 const r0=Math.floor((j+1)/2)+1;
 return Array.from({length:n},(_,i)=>{
  const k=m+i;
  let w=Math.max(0,(k-j-3*r0-1)*x+(2*r0-1)*y+(r0-1)*u+4*r0*mu);
  for(let r=1;r<r0;r++)w=Math.max(w,(k-j-r-2)*y+(r-1)*u+4*r*mu);
  return w;
 });
 });
 return B(m+n)*z-cost(m,n,p)-assign(a);
}
function generic(z,s){
 const m=32,n=27,g=5*(z+mu)-v;
 const rr=Math.max(5*s+603000,3*(s+g)); // 15 times r: 15*.00067*Q=603000.
 if(!(rr<15*(z-5*mu)))throw Error("radius");
 let loss=0;
 for(let j=0;j<n;j++){
  const k=m+n-1-j;
  loss+=Math.max(0,(k-j-6)*rr+15*s,(k-j-5)*rr+15*g);
 }
 return 15*(B(m+n)*z-cost(m,n,15870000))-loss;
}
const pad6=18600,pad5=15600;
let A=[],D=[],E=[];
const breakZ=(3*U/2+v-pad6)/6;
if(!(Number.isSafeInteger(breakZ)&&z0<breakZ&&breakZ<zt))throw Error("z split");
for(const z of [z0,breakZ,zt]){
 const S=6*z-v+pad6;
 if(!(z<S&&S-z<U&&U<2*z))throw Error("simple polygon");
 let V=[[0,0],[z,0],[z,S-z]];
 if(3*U<=2*S)V.push([S-U,U],[U/2,U]);else V.push([S/3,2*S/3]);
 for(const [x,u] of V)A.push(simple(z,x,u));
}
for(const z of [z0,zt]){
 const S=5*z-v+pad5;
 if(!(0<S&&S<z))throw Error("double triangle");
 for(const [x,y,u] of [[0,0,0],[S,0,0],[S/2,S/2,0],[S/2,S/2,S/2]])D.push(two(z,x,y,u));
 for(const s of [0,6*z-v+pad6])E.push(generic(z,s));
}
shearCheck(32,30);shearCheck(38,36);
for(const [label,a,scale] of [["square-root disk",A,Q],["two roots",D,Q],["non-separated disk",E,15*Q]]){
 if(a.some(q=>!Number.isSafeInteger(q)||q<=0))throw Error(label+" "+a);
 console.log({label,corners:a.length,margin:Math.min(...a)/scale});
}
