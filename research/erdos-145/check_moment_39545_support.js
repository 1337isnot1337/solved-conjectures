// Exact strip and masked support checks at beta = 3.9545.
const Q=1000000000n,h0=160970000n,et=50000n,eps=100000n,kap=1000n,v0=Q-h0,p0=1303n*h0/1000n+kap;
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
  if(S>=0n&&360n*A>1303n*S){const M=W+A*Z0-v0*c;if(M>best)best=M;}
 }
 if(best<=0n)throw Error("support");
 margins.push(Number(best)/Number(Q*v0));
}
const R=48000000000n,mu=2400000n,e=48000000n,e2=4800000n,ka=48000n;
let least=1;
for(const h of [7726560000n,7800000000n]){
 const v=R-h,p=1303n*h/1000n+ka,raw=3n*R+7n*p-2n*v;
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
// Exact strict comparisons from the moment transfer:
if(!(18636n*16097n<300000000n))throw Error("overlap");
console.log({margins,fourRootLeast:least});
