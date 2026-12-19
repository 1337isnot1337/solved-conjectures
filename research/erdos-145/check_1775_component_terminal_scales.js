// Erdős #145: exact generic-radius improvement at proposed width .1775.
"use strict";
const K=30000000,pMax=7935000,v=24675000,mu=1500,lo=5323500;
const bin=n=>n*(n-1)/2;
const specs=[
 ["fifth, mixed",5,300000,0,60,55,0,7935000,5656500],
 ["fifth, pure",5,750000,0,70,65,0,7935000,5817000],
 ["sixth jet, mixed",6,4350000,13500,80,75,1,7935000,5656500],
 ["sixth jet, pure",6,6150000,2250000,80,75,2,7500000,5817000],
 ["sixth jet, pure, upper band",6,5760000,1950000,80,75,2,7890000,5817000]
];
for(const [name,h,B,C,m,n,sh,p,hi] of specs){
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

const ord=(i,j)=>Array.from({length:i},(_,k)=>[k,j]);
const mix9=[...ord(5,0),...ord(3,1),...ord(1,2)];
const mix11=[...ord(6,0),...ord(3,1),...ord(2,2)];
const mix13=[...ord(6,0),...ord(3,1),...ord(3,2),...ord(1,3)];
const pure6=[...ord(4,0),...ord(2,1)];
const pure8=[...ord(4,0),...ord(3,1),...ord(1,2)];
const raw=[
 ["mixed 11",5656500,7398000,7800000,mix11,[31,3],true],
 ["mixed 9",5656500,7800000,7920000,mix9,[22,2],true],
 ["mixed 13",5656500,7920000,7935000,mix13,[42,4],true],
 ["pure 6",5817000,7398000,7605000,pure6,[10,1],false],
 ["pure 8",5817000,7605000,7935000,pure8,[16,2],false]
];
for(const [name,z,p0,p1,cols,ij,mixed] of raw){
 if(cols.some(([i,j])=>mixed?i>=3&&j>=1:i+j>=4))throw Error("leading support");
 const W=[];for(let i=0;i<16;i++)for(let j=0;j<16;j++)W.push(i*z+j*v);
 W.sort((a,b)=>a-b);
 if(W[cols.length-1]>=16*Math.min(z,v))throw Error("weight grid");
 const q=W.slice(0,cols.length).reduce((s,x)=>s+x,0);
 if(q!==ij[0]*z+ij[1]*v)throw Error("weight identity");
 const m=Math.min(...[p0,p1].map(p=>q-cols.reduce((s,[i,j])=>s+i*p+j*(K-2*p),0)));
 if(!Number.isSafeInteger(m)||m<=0)throw Error(name);
 console.log({name,margin:m/K});
}
