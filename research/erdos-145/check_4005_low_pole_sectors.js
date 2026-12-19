// Erdős dot 2, #145. Widened low-pole comparisons for the 4.005 draft.
// Covers the one- and two-pole fallback regions, and the (5,2,0) split.
// Same affine/concavity tests as check_4003_low_pole_sectors.js; a display
// threshold is reduced only where direct exact positivity still holds.
// The cap-three terminal stage rises to .1801; larger stages in the generic
// low-pole tests still extend to .186. Not a full 4.005 moment theorem.
// check_one_pole_slow_others.js
;(()=>{
const Q=12000000n, C=1920000n, mu=600n, U=960000n, gap=12000n;
let least=1,count=0;
for(const [h,z] of [[1890744n,1890144n],[2060400n,2059800n],[1890744n,2232000n],[2060400n,2232000n]])for(const s of [1092000n,z]){
 const v=Q-h,p=4n*h/3n+6900n,A=6n*z-v-s+C;
 const R=[U+gap,A/4n+gap,2n*C/5n+gap].reduce((a,b)=>a>b?a:b);
 if(A%4n!==0n||!(s>R&&R>U&&6n*z-v-s+C-4n*R+6n*mu<0n&&2n*C-5n*R+6n*mu<0n))throw Error("large circle");
 const g=v-6n*(z-s),d=6n*s-C;
 const beta=(g<d?g:d)-s-C-8n*mu;
 if(!(beta>0n))throw Error("small circle");
 const H=2n*(s-R)+beta,M=(2n*z-R-p)*H-2n*(s-R)**2n;
 if(M<=0n)throw Error("margin");
 least=Math.min(least,Number(M)/Number(Q*H));count++;
}
const cap3=1987200n,v=Q-cap3,p=4n*cap3/3n+6900n,Z=2161200n;
if(!(16n*Z+2n*v>3n*Q+7n*p&&6n*(Z+mu)-v<1280400n+C))throw Error("cap three arithmetic");
console.log({count,least});

})();
// check_balanced_intermediate_poles.js
;(()=>{
const Q=6000000n, B=240000n, mu=300n, d=24000n, smin=546000n, split=720000n;
let count=0,min=1;
const hs=[[945372n,945072n],[1030200n,1029900n],[945372n,1116000n],[1030200n,1116000n]];
for(const [h,z] of hs)for(const K of [6n,7n])for(const s of K===6n?[smin,split]:[split,z]){
 const v=Q-h,p=4n*h/3n+3450n,u=s-d;
 const r0=3n*z-v/2n-s+d/2n+B/2n+6000n,rho=r0>B?r0:B;
 const a=v-K*(z-u)+(s-u),b=(K-1n)*u-B;
 const beta=(a<b?a:b)-K*mu-2n*u-B-2n*d;
 if(!(u>rho&&beta>d&&z>s-1n&&2n*B-3n*rho+6n*mu<0n&&6n*z-v-2n*s+d+B-2n*rho+6n*mu<0n))throw Error("scales");
 const H=4n*(s-rho)+beta-d,M=(2n*z-rho-p)*H-4n*(s-rho)**2n;
 if(M<=0n)throw Error("margin");
 min=Math.min(min,Number(M)/Number(Q*H));count++;
}
console.log({count,worstMargin:min});

})();
// check_split_uneven_pole_rank.js
;(()=>{
// Coefficient scale for all quadratic forms and affine checks.
const Q=6000000n,B=240000n,mu=300n,D=24000n;
const hz=[[945372n,945072n],[1030200n,1029900n],[945372n,1116000n],[1030200n,1116000n]];
let forms=0,points=0,min=1;
for(const [h,z] of hz){
 const vs=[];
 for(const [a,b,c,j,k] of [[546000n,720000n,480000n,6n,6n],[720000n,744000n,480000n,7n,6n],[744000n,z,480000n,7n,6n],[744000n,z,720000n,7n,7n]]){
  for(const s of [a,b]){
   const top=(k===6n&&s-D>720000n)?720000n:s-D;
   vs.push([s,c,j,k],[s,top,j,k]);
  }
 }
 for(const [s,u,K1,K2] of vs){
  const v=Q-h,p=4n*h/3n+3450n,r0=3n*z-(v+s+u-B)/2n+6000n,R=r0>B?r0:B;
  const a1=v-K1*(z-s),a2=(K1+1n)*s-(s+u+B);
  const b1=v-K2*(z-u)+(s-u),b2=(K2-1n)*u-B;
  const beta1=(a1<a2?a1:a2)-K1*mu-s-u-B-2n*mu;
  const beta2=(b1<b2?b1:b2)-K2*mu-2n*u-B;
  if(!(u>R&&s-D>=u&&beta1>0n&&beta2>0n&&6n*z-v-s-u+B-2n*R+6n*mu<0n&&2n*B-3n*R+6n*mu<0n))throw Error("scales");
  // Quadratic numerator is scaled by 8Q. Cross term is xy, not 2xy.
  const t1=2n*(s+u)+beta1,t2=4n*u+beta2;
  if(!(t1>4n*R&&t2>4n*R))throw Error("index order");
  for(const tt of [t1,t2]){
   const F=8n*(2n*z-p-R),L=16n*(R-s),M=16n*(R-u);
   const A=4n*s+t1+2n*beta1-8n*R,C=4n*u+t2+2n*beta2-8n*R,H=8n*u+2n*tt-16n*R;
   const test=(x,y,d)=>{
    if(d<0n){d=-d;x=-x;y=-y}
    if(!(d>0n&&x>=0n&&y>=0n&&x+y<=d))return;
    const N=F*d*d+(L*x+M*y)*d+A*x*x+H*x*y+C*y*y;
    if(N<=0n)throw Error("margin");
    min=Math.min(min,Number(N)/Number(8n*Q*d*d));points++;
   };
   test(0n,0n,1n);test(1n,0n,1n);test(0n,1n,1n);
   test(-L,0n,2n*A);test(0n,-M,2n*C);
   const den=2n*(A-H+C), num=-L+M-H+2n*C;
   test(num,den-num,den);
   const det=4n*A*C-H*H;
   test(-2n*C*L+H*M,-2n*A*M+H*L,det);
   forms++;
  }
 }
}
console.log({forms,points,worstMargin:min});

})();
;(()=>{
const Q=192000000n, mu=9600n, eps=192000n;
let triple=1, pair=1, count=0;
for(const h of [31795200n,32601600n]){
 const v=Q-h,p=4n*h/3n+110400n;
 const raw=3n*Q+7n*p-2n*v;
 
 const top=(raw+15n)/16n+mu;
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
   if(n<=0n)throw Error("margin");
   triple=Math.min(triple,Number(n)/Number(Q*a));count++;
  }
 }
}
// Stage-width nearest balanced pair, with arbitrary principal columns.
const B=7680000n, d=768000n;
for(const h of [30251904n,32966400n]){
 const v=Q-h,p=4n*h/3n+110400n;
 for(const z of [h-mu,35712000n]){
   const s=z,u=s-d,K=7n;
   const rho=[B,3n*z-v/2n-s+d/2n+B/2n+eps].reduce((a,b)=>a>b?a:b);
   const x=v-K*(z-u)+d,y=(K-1n)*u-B,beta=(x<y?x:y)-K*mu-2n*u-B-2n*d-4n*mu;
   const a=4n*(s-rho)+beta-d,n=(2n*z-p-rho)*a-4n*(s-rho)**2n;
   if(!(u>rho&&beta>d&&6n*z-v-2n*s+d+B-2n*rho+6n*mu<0n&&2n*B-3n*rho+6n*mu<0n))throw Error("balanced scales");
   if(n<=0n)throw Error("balanced margin");
   pair=Math.min(pair,Number(n)/Number(Q*a));count++;
 }
}
console.log({count,triple,pair});

})();
