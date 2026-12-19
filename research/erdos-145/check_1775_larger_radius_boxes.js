// Erdős #145: exact generic-radius improvement at proposed width .1775.
"use strict";
const K=30000000,pMax=7935000,v=24675000,mu=1500,lo=5323500,hi=5943000;
const bin=n=>n*(n-1)/2;
const specs=[
 ["fifth jet",5,1050000,0,32,27,0],
 ["either jet, no shear",6,7050000,3300000,85,80,0],
 ["sixth jet, mixed",6,5490000,1710000,80,75,1],
 ["sixth jet, pure, p=.25",6,6600000,2550000,80,75,2,7500000],
 ["sixth jet, pure, upper band",6,6240000,2340000,80,75,2,7890000]
];
for(const [name,h,B,C,m,n,sh,p=pMax] of specs){
 let excess=0,slope=bin(m)+bin(n)-2*n;
 if(sh===1)for(let j=0;j<n;j++){excess+=Math.floor(j/3)*(K-5*p);slope-=5*Math.floor(j/3);}
 if(sh===2)for(let w=2;w<=n+1;w++){const a=Math.max(0,Math.floor(w/2)-1);excess+=a*(2*K-8*p);slope-=8*a;}
 if(sh===2?slope>=0:slope<=0)throw Error('wrong endpoint direction');
 const base=n*K+(bin(m)+bin(n)-2*n)*p+excess;
 if(m<n+5 || B>C+lo || B>2*lo || C>lo)throw Error("invariance or support");
 const margins=[],rad=[];
 for(const z of [lo,hi])for(const s of [0,h*z-v+9300]){
  const g=5*(z+mu)-v;
  const rr=Math.max(0,10*s,6*(s+g),30*(s-B),15*(s-C)); // 30 times scaled radius exponent
  let loss=0;
  for(let j=0;j<n;j++){
   const k=m+n-1-j;
   loss+=Math.max(0,(k-j-6)*rr+30*s,(k-j-5)*rr+30*g);
  }
  const mar=30*(bin(m+n)*z-base)-loss;
  if(!Number.isSafeInteger(mar)||mar<=0 || 30*(z-5*mu)<=rr)throw Error(name+" corner");
  margins.push(mar/(30*K));rad.push((30*z-rr)/(30*K));
 }
 console.log({name,margins,radius:Math.min(...rad)});
}
if(!(4*hi<v&&v<5*hi&&15*hi+v>3*K+3*pMax))throw Error("terminal");
