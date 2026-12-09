// Erdős dot 2, #145. Exact checks for quartics with a separated simple slope root.
const Q=1000000000n,v=822500000n,zL=177450000n,zR=205500000n,mu=50000n,
 uCap=1000000n,dCap=60000000n,lambda=4000000n;
const max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
const configs=[
 {m:32n,n:30n,p:260000000n,reps:0n,k:0,ds:[0n]},
 {m:55n,n:54n,p:264500000n,reps:0n,k:0,ds:[dCap]},
 {m:30n,n:28n,p:264500000n,reps:26n,k:2,ds:[0n,dCap]},
 {m:24n,n:22n,p:264500000n,reps:19n,k:1,ds:[0n,dCap]},
];
for(const {m,n,p,reps,k,ds} of configs){
 const T=(m+n)*(m+n-1n)/2n;
 let extra=m*n-3n*n;
 for(let j=0n;j<n;j++){
   let r=(j+1n)/2n+1n;
   extra+=max(0n,2n*r-1n-(m-j-3n));
 }
 if(k===1&&(reps>m-4n||reps>n-3n)||k===2&&(reps>m-4n||reps>n-2n))throw Error("replacement indices");
 let best=10n**30n;
 for(const z of [zL,zR]){
   const g=5n*z-v;
   if(!(g>0n&&g<z&&3n*g>5n*mu))throw Error("polygon break");
   for(const s of [0n,g,z])for(const d of ds){
     const cost=n*Q+(m*(m-1n)/2n+n*(n-1n)/2n-2n*n)*p
       +reps*((k===1?Q-5n*p:k===2?2n*Q-8n*p:0n)+d);
     let loss=0n;
     for(let j=0n;j<n;j++){
       const degree=m+n-1n-j,r=(j+1n)/2n+1n;
       loss+=max(0n,(degree-j-3n*r-1n)*s+r*(5n*mu-max(0n,s-g))-(r-1n)*d);
     }
     best=min(best,T*z-cost-loss-uCap*extra);
   }
 }
 if(best<=0n)throw Error("annular loss "+best);
 console.log({m:Number(m),n:Number(n),reps:Number(reps),penalty:Number(extra),margin:Number(best)/Number(Q)});
}
const rem=[
 zL-lambda-4n*mu,v-4n*(zR+mu),lambda-2n*uCap,
 3n*(lambda-uCap)-2n*uCap-5n*mu,
 1770n*zL-30n*Q-810n*264500000n-784n*lambda,
 v-4n*zR,5n*zR-v,15n*zR+v-3n*Q-3n*264500000n
];
if(rem.some(x=>x<=0n))throw Error("outer slope checks");
console.log({outerChecks:rem.length});