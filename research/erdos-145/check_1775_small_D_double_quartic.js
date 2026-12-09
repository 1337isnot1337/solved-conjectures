// Erdős #145, proposed width .1775, two-root small-D continuation.
// All exponents in millionths. Results are integer scaled margins.
"use strict";
const p=264500,v=822500,mu=50,u=450;
const zs=[177450,205500];
const bin=n=>n*(n-1)/2;
function margin(m,n,z,x,y,d,shear){
 const rs=Array.from({length:n},(_,j)=>Math.floor((j+2)/4)+1);
 const G=Math.min(2*x,2*x+y-(6*z-v))-6*mu;
 const offsets=rs.map((r,j)=>-(j+3*r+1)*x+(2*r-1)*y-r*G-(r-1)*d).sort((a,b)=>b-a);
 const loss=offsets.reduce((s,off,j)=>s+Math.max(0,(m+n-1-j)*x+off),0)
   + u*(m*n+2*rs.reduce((a,b)=>a+b,0));
 const reps=shear ? rs.reduce((s,_,j)=>s+Math.floor(j/3),0) : 0;
 const cost=1e6*n+(bin(m)+bin(n)-2*n)*p+reps*(1e6-5*p+d);
 return bin(m+n)*z-cost-loss;
}
let fifth=[],sixth=[];
for(const z of zs){
 const S=5*z-v+5*mu+50010;
 for(const [x,y] of [[0,0],[S,0],[S/2,S/2]]) fifth.push(2*margin(10,8,z,x,y,100000,false));
 const T=6*z-v+310;
 if(!(z<T && T<2*z)) throw Error("polygon");
 for(const d of [100000,180000])
  for(const [x,y] of [[0,0],[z,0],[z,T-z],[T/2,T/2]]) sixth.push(2*margin(15,14,z,x,y,d,true));
}
for(const [j,vals] of [[5,fifth],[6,sixth]]) {
 if(!vals.every(x=>Number.isSafeInteger(x)&&x>0)) throw Error("margin failure "+j+": "+vals.join(","));
 console.log("jet "+j+": "+vals.length+" exact vertices; minimum "+Math.min(...vals)/2e6);
}
