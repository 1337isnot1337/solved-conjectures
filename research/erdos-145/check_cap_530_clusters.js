const Q=576000000n, mu=28800n, eps=576000n, d=4608000n;
let r4=1,r3=1,zero=1,count=0;
for(const h of [93600000n,95328000n]){
 const v=Q-h,p=4n*h/3n+576n,raw=3n*Q+7n*p-2n*v;
 if(raw%16n!==0n)throw Error("raw");
 const top=raw/16n+mu;
 if(!(4n*top<v&&v<5n*top))throw Error("raw weights");
 for(const z of [h-mu,top]){
   const T=2n*z-p-eps,E=7n*(z+mu)-v,E4=6n*(z+mu)-v;
   const zf=[7n*T-2n*E-6n*mu,v-E-6n*(z-T)-6n*mu,6n*T-2n*E4-5n*mu,v-E4-5n*(z-T)-5n*mu,T,z-T,2n*T-E4];
   if(zf.some(x=>x<=0n))throw Error("zero-free condition");
   zero=Math.min(zero,Number(zf.reduce((a,b)=>a<b?a:b))/Number(Q));
   for(const s of [T,z]){
     const b=E4>s?E4-s:0n,rho=[eps,b+eps,(5n*z-v-s+b+2n)/3n+eps].reduce((a,b)=>a>b?a:b);
     const a1=v-5n*(z-s),a2=6n*s-E4,beta=(a1<a2?a1:a2)-E4-7n*mu;
     if(!(rho<s&&rho>b&&5n*z-v-s+b-3n*rho+5n*mu<0n&&beta>0n))throw Error("four-root scales");
     const H=2n*(s-rho)+beta,N=(2n*z-p-rho)*H-2n*(s-rho)**2n;
     if(1000n*N<=10n*Q*H)throw Error("four-root margin");
     r4=Math.min(r4,Number(N)/Number(Q*H));count++;
   }
   if((E+2n*d)%3n!==0n)throw Error("upper vertex");
   for(const s of [T,(E+2n*d)/3n]){
     const u=s-d,rho=eps,a1=v-6n*(z-u),a2=4n*u,beta=(a1<a2?a1:a2)-3n*u-6n*mu-9n*d;
     if(!(u>rho&&z>s&&6n*z-v-3n*u+6n*mu<0n&&rho>6n*mu&&beta>0n))throw Error("three-root scales");
     const H=6n*(s-rho)+beta,N=(2n*z-p-rho)*H-6n*(s-rho)**2n;
     if(1000n*N<=2n*Q*H)throw Error("three-root margin");
     r3=Math.min(r3,Number(N)/Number(Q*H));count++;
   }
 }
}
console.log({count,r4,r3,zero});
