const Q=192000000n, mu=9600n, eps=192000n;
let triple=1, pair=1, count=0;
for(const h of [31776000n,32601600n]){
 const v=Q-h,p=4n*h/3n+192n;
 const raw=3n*Q+7n*p-2n*v;
 if(raw%16n!==0n)throw Error("nonintegral terminal");
 const top=raw/16n+mu;
 if(!(4n*top<v&&v<5n*top))throw Error("raw sum");
 for(const z of [h-mu,top]){
  const E=6n*(z+mu)-v,T=2n*z-p-eps;
  if(!(T<z&&T>0n&&2n*T>E&&6n*T-2n*E-5n*mu>0n&&v-E-5n*(z-T)-5n*mu>0n))throw Error("zero-free");
  for(const s of [T,z]){
   const b=E>s?E-s:0n;
   const rho=[eps,b+eps,(5n*z-v-s+b)/3n+eps+1n].reduce((a,b)=>a>b?a:b);
   if(!(s>rho&&rho>b&&5n*z-v-s+b-3n*rho+5n*mu<0n))throw Error("split");
   const x=v-5n*(z-s),y=6n*s-E,beta=(x<y?x:y)-E-7n*mu;
   if(!(beta>0n))throw Error("beta");
   const a=2n*(s-rho)+beta,n=(2n*z-p-rho)*a-2n*(s-rho)**2n;
   if(n*1000n<=8n*Q*a)throw Error("margin");
   triple=Math.min(triple,Number(n)/Number(Q*a));count++;
  }
 }
}
// Stage-width nearest balanced pair, with arbitrary principal columns.
const B=7680000n, d=768000n;
for(const h of [30314880n,32928000n]){
 const v=Q-h,p=4n*h/3n+192n;
 for(const z of [h-mu,35712000n]){
   const s=z,u=s-d,K=7n;
   const rho=[B,3n*z-v/2n-s+d/2n+B/2n+eps].reduce((a,b)=>a>b?a:b);
   const x=v-K*(z-u)+d,y=(K-1n)*u-B,beta=(x<y?x:y)-K*mu-2n*u-B-2n*d-4n*mu;
   const a=4n*(s-rho)+beta-d,n=(2n*z-p-rho)*a-4n*(s-rho)**2n;
   if(!(u>rho&&beta>d&&6n*z-v-2n*s+d+B-2n*rho+6n*mu<0n&&2n*B-3n*rho+6n*mu<0n))throw Error("balanced scales");
   if(n*100000n<=90n*Q*a)throw Error("balanced margin");
   pair=Math.min(pair,Number(n)/Number(Q*a));count++;
 }
}
console.log({count,triple,pair});
