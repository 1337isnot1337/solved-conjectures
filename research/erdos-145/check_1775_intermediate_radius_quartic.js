// Exact subset-dynamic-programming check, Erdős #145, two-chart quartic.
"use strict";
const scale=2000000,pMax=529000,v=1645000,mu=100,u=900;
const bin=n=>n*(n-1)/2;
function maximumAssignment(a) {
 const n=a.length, f=Array(1<<n).fill(-Infinity);
 f[0]=0;
 for(let mask=0;mask<(1<<n)-1;mask++) {
  let j=0;
  for(let t=mask;t;t&=t-1)j++;
  for(let k=0;k<n;k++)if(!(mask&(1<<k)))
   f[mask|(1<<k)]=Math.max(f[mask|(1<<k)],f[mask]+a[j][k]);
 }
 return f.at(-1);
}
function margin(m,n,z,x,y,d,rep,stagger,p=pMax){
 let gv=r=>Math.min(2*r,r+x+y-(6*z-v))-6*mu;
 let A=Array.from({length:n},(_,j)=>{
  let j1=Math.min(j,Math.ceil(j/2)+(stagger&&(j%4===0||j%4===3)?1:0)),j2=j-j1;
  let r1=Math.floor((j1+1)/2)+1,r2=Math.floor((j2+1)/2)+1;
  return Array.from({length:n},(_,i)=>{
   let k=m+i, r=r1;
   let a=Math.max(0,(k-j1-3*r-1)*x+(2*r-1-j2)*y+(2*r-1)*u-r*gv(x)-(r-1)*d);
   for(r=r2;r<r1;r++) a=Math.max(a,(k-j-r-2)*y+(2*r-1)*u-r*gv(y)-(r-1)*d);
   for(r=1;r<r2;r++) a=Math.max(a,(k-j+r-3)*u-(r-1)*d);
   return a;
  });
 });
 return bin(m+n)*z - (n*scale+(bin(m)+bin(n)-2*n)*p+rep*(scale-5*p+d))-maximumAssignment(A);
}
function stats(m,n,ds,rep,stagger,p){
 const result=[];
 for(const z of [354900,411000]){
  const T=6*z-v+620;
  if(!(z<T && T<2*z))throw Error("polygon");
  for(const [x,y] of [[0,0],[z,0],[z,T-z],[T/2,T/2]])for(const d of ds)
   result.push([margin(m,n,z,x,y,d,rep,stagger,p),z,x,y,d]);
 }
 if(result.some(row=>row.some(x=>!Number.isSafeInteger(x))))throw Error("not exact");
 return result.sort((a,b)=>a[0]-b[0]);
}

for(const [name,m,n,ds,rep,stagger,p] of [
 ["repeated shear",13,11,[360000,635000],15,true],
 ["plain, large d",13,11,[672000],0,true,pMax],
 ["plain, lower divisor band",13,11,[635000],0,true,527500]
]) {
 const a=stats(m,n,ds,rep,stagger,p);
 if(a[0][0]<=0)throw Error(name+": "+a[0]);
 console.log(name+": "+a.length+" exact vertices; minimum "+a[0][0]/scale);
}
