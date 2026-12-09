const Q=6000000n, B=240000n, mu=300n, d=24000n, smin=546000n, split=720000n;
let count=0,min=1;
const hs=[[947340n,947040n],[1029000n,1028700n],[947340n,1116000n],[1029000n,1116000n]];
for(const [h,z] of hs)for(const K of [6n,7n])for(const s of K===6n?[smin,split]:[split,z]){
 const v=Q-h,p=4n*h/3n+6n,u=s-d;
 const r0=3n*z-v/2n-s+d/2n+B/2n+6000n,rho=r0>B?r0:B;
 const a=v-K*(z-u)+(s-u),b=(K-1n)*u-B;
 const beta=(a<b?a:b)-K*mu-2n*u-B-2n*d;
 if(!(u>rho&&beta>d&&z>s-1n&&2n*B-3n*rho+6n*mu<0n&&6n*z-v-2n*s+d+B-2n*rho+6n*mu<0n))throw Error("scales");
 const H=4n*(s-rho)+beta-d,M=(2n*z-rho-p)*H-4n*(s-rho)**2n;
 if(M*100000n<=90n*Q*H)throw Error("margin");
 min=Math.min(min,Number(M)/Number(Q*H));count++;
}
console.log({count,worstMargin:min});
