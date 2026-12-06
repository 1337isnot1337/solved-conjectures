// Erdős dot 2, #145. Mixed quartic two-root case with iterated graded shear.
const Q=1000000000n,v=822500000n,z0=177450000n,z1=205500000n,mu=50000n,
 p=264500000n,uCap=450000n,dCap=100000000n,lambda=4000000n,bCut=1000000n;
const max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
const m=49n,n=48n,T=(m+n)*(m+n-1n)/2n;
let R=0n,extra=m*n;
for(let j=0n;j<n;j++){R+=j/3n;extra+=2n*((j+2n)/4n+1n);}
if(R!==360n||m<n+1n)throw Error("graded support");
const slope=m*(m-1n)/2n+n*(n-1n)/2n-2n*n-5n*R;
if(slope!==408n)throw Error("scale cost");
let all=[];
for(const z of [z0,z1])for(const [x,y] of [[0n,0n],[z,0n],[z,z]])for(const d of [0n,dCap]){
 const gain=min(2n*x,2n*x+y-(6n*z-v))-6n*mu;
 if(x!==0n&&3n*x-2n*y+gain<=0n)throw Error("ordering");
 let loss=0n;
 for(let j=0n;j<n;j++){
  const k=m+n-1n-j,r=(j+2n)/4n+1n;
  loss+=max(0n,(k-j-3n*r-1n)*x+(2n*r-1n)*y-r*gain-(r-1n)*d);
 }
 all.push(T*z-(n+R)*Q-slope*p-R*d-loss-uCap*extra);
}
const checks=[
 bCut-2n*uCap,lambda-3n*uCap,
 lambda-5n*uCap-8n*mu,v-2n*z1-uCap,
 z0-uCap-4n*mu,v-4n*(z1+mu)
];
if(all.concat(checks).some(x=>x<=0n))throw Error("failed");
console.log({vertexChecks:all.length,minMargin:Number(all.reduce(min))/Number(Q),
 support:[Number(m),Number(n)],repetitions:Number(R),outerChecks:checks.length});

{
 // Small mixed coefficient: the fifth jet cuts the root-distance triangle.
 const m=30n,n=28n,T=(m+n)*(m+n-1n)/2n;
 const cost=n*Q+(m*(m-1n)/2n+n*(n-1n)/2n-2n*n)*p;
 let extra=m*n;
 for(let j=0n;j<n;j++)extra+=2n*((j+2n)/4n+1n);
 let checks=[];
 for(const z of [z0,z1]){
   const sig=5n*z-v+5n*mu+uCap;
   if(sig<=0n)throw Error("fifth jet");
   for(const [x,y] of [[0n,0n],[2n*sig,0n],[sig,sig]]){
     // x,y and all losses are in doubled exponent units.
     const gain=min(2n*x,2n*x+y-2n*(6n*z-v))-12n*mu;
     const offsets=[];
     for(let j=0n;j<n;j++){
       const r=(j+2n)/4n+1n;
       offsets.push((-j-3n*r-1n)*x+(2n*r-1n)*y-r*gain);
     }
     offsets.sort((a,b)=>a>b?-1:a<b?1:0);
     const loss=offsets.reduce((s,a,i)=>s+max(0n,(m+n-1n-BigInt(i))*x+a),0n);
     checks.push(2n*(T*z-cost-uCap*extra)-loss);
   }
 }
 if(checks.some(x=>x<=0n))throw Error("fifth-jet margins "+checks);
 console.log({fifthJetChecks:checks.length,minimum:Number(checks.reduce(min))/Number(2n*Q)});
}
