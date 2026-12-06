// Exact strip and masked support checks at beta = 3.9565.
const Q=30000000000n,h0=4825218000n,et=3000n,eps=3000n,kap=30000n,v0=Q-h0,p0=3913n*h0/3000n+kap;
const T0=p0*(Q-2n*p0)+eps*v0,V0=v0*v0,Z0=(h0-et)*v0-T0;
const sort=(a,b)=>a<b?-1:a>b?1:0;
let At=[],margins=[];
for(let i=0;i<40;i++)for(let j=0;j<40;j++)At.push(BigInt(i)*T0+BigInt(j)*V0);
At.sort(sort);
for(const [a,b] of [[7,0],[4,1],[2,2],[0,3],[1,2],[6,0]]){
 let C=[];
 for(let i=0;i<40;i++)for(let j=0;j<40;j++)if(i<a||j<b)
  C.push([BigInt(i)*p0+BigInt(j)*(Q-2n*p0),BigInt(i-2*j)]);
 C.sort((a,b)=>sort(a[0],b[0]));
 let W=0n,c=0n,S=0n,best=0n;
 for(let i=0;i<40;i++){
  const A=BigInt(i*(i+1)/2);
  W+=At[i];c+=C[i][0];S+=C[i][1];
  if(S>=0n&&1080n*A>3913n*S){const M=W+A*Z0-v0*c;if(M>best)best=M;}
 }
 if(best<=0n)throw Error("support");
 margins.push(Number(best)/Number(Q*v0));
}
const R=480000000000n,mu=24000000n,e=480000000n,e2=48000000n,ka=480000n;
const rootMargins=[];
for(const full of [false,true]){
let least=1;
for(const h of [full?76896000000n:77203488000n,78000000000n]){
 const v=R-h,p=(full?4n*h/3n:3913n*h/3000n)+ka,raw=3n*R+7n*p-2n*v;
 if(raw%16n!==0n)throw Error("raw");
 const top=raw/16n+mu;
 if(!(4n*top<v&&v<5n*top))throw Error("terminal");
 for(const z of [h-mu,top]){
  const T=2n*z-p-e,T2=2n*z-p-e2,E=6n*(z+mu)-v,E2=7n*(z+mu)-v;
  if(!(2n*T>E && T<z && T2<z && 6n*T-2n*E>5n*mu && v-E-5n*(z-T)>5n*mu &&
       7n*T2-2n*E2>6n*mu&&v-E2-6n*(z-T2)>6n*mu))throw Error("zero-free");
  for(const s of [T,z]){
   const b=E>s?E-s:0n,rho=[e,b+e,(5n*z-v-s+b+2n)/3n+e].reduce((a,b)=>a>b?a:b);
   const x=v-5n*(z-s),y=6n*s-E,beta=(x<y?x:y)-E-7n*mu,H=2n*(s-rho)+beta;
   if(!(rho<s&&beta>0n&&5n*z-v-s+b-3n*rho+5n*mu<0n))throw Error("pole scale");
   const M=(2n*z-p-rho)*H-2n*(s-rho)**2n;
   if(M<=0n)throw Error("pole margin");
   least=Math.min(least,Number(M)/Number(R*H));
  }
 }
}
rootMargins.push(least);
}
// Exact checks for the rational-graph prerequisites on the whole narrower band.
for(const h of [77203488000n,78000000000n]){
 const lo=R-4913n*h/1000n-ka,hi=3913n*h/3000n+ka;
 if(!(5n*lo>R && h+3n*hi<R && 8n*lo-R-3n*h>0n && 4n*(h-mu)>R-2n*lo))throw Error("rational graph");
}
// Rational graph bounds on the full power-four strip, with the split at p=.2.
for(const h of [76896000000n,78000000000n]){
 const lo=R-5n*h-ka,hi=4n*h/3n+ka;
 if(!(h+3n*hi<R && h+4n*(R/5n)<R && 8n*(R/5n)-R-3n*h>0n && 4n*(h-mu)>R-2n*lo))throw Error("full rational graph");
}
// Exact raw stopping exponent for the A_6 nonzero branch of cap (6,3,0).
for(const h of [76896000000n,78000000000n]){
 const v=R-h,p=4n*h/3n+ka;
 const N=4n*R+6n*p+4n*h+34n*mu;
 if(!(4n*N<34n*v && 34n*v<5n*N && 16n*N<34n*(3n*R+7n*p-2n*v+16n*mu)))throw Error("A6 raw stop");
}
if(!(1817n*4313n<8000000n))throw Error("Case 1 overlap");
// Exact strict comparisons from the moment transfer:
if(!(4663n*1608406n<7500000000n))throw Error("overlap");
console.log({margins,fourRootLeast:rootMargins});
