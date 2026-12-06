// Erdős dot 2, #145. Early widened-cap partial result, order 4.005.
// The first cap below h=.1578 between .157562 and .1578 permits deg B=4
// in F=A(d)+B(d)q+D(d)q^2, deg A<=6, deg D<=1 (see support masks).
// This note treats genuinely new B4!=0. It proves a larger raw shear
// degree and clears the maximum-root cases, not a 4.005 moment theorem.
//
// Constant nonzero D: in the integer cubic shear Z=bq-P3(d-d_*),
// c3!=0 follows from the strict accuracy relative to alpha3=-4n/d_*^5.
// The pure seventh-degree term is b B4 c3, so the transformed degree is
// exactly seven. For the competing quartic shear, set its x^4 coefficient
// to one and target b~1/alpha4, alpha4=5n/d_*^6. The pure eighth term
// vanishes for at most one value of b because its coefficient is D+b B4.
// In the normalized three-dimensional reciprocal-target lattice, test
// the covering radius, not just one target. If it is <=1, choose points
// at distance <=1 from the two targets (1/(T alpha4) +/- 3,0,0), where
// T=X^(k-4a+6p-1), a=p-r. Their b-intervals are disjoint, and both
// b approximate the reciprocal within O(T), are positive, and allow the
// same coefficient precision. Use the point avoiding the cancellation.
// If the covering radius exceeds one, use the existing dual vector and
// rank-two cubic section. In the ordinary quartic rounding case just
// try two successive rounded integers near the reciprocal. The original
// error bounds are unaffected by these constant-size changes.
// Thus our square exponents are 7(h-t)-.00005 and 8(h-t)-.00005.
//
// Linear D, at a center with six roots of U=B+2Df close in one fixed
// disk (f=(1+w)^-2): split off the six-root factor of the degree-six
// numerator (1+w)^2 U. Then the coefficients U0,...,U5 are small in units
// of M (fixed disk chosen sufficiently small), and the limiting jets are
// B=-2[Df]_{<=4}, D0=(5/6)D1, B4=-(1/3)D1 in normalized coordinates.
// Here |D1| is comparable to M. Returning to raw coordinates, B4/D1
// is negative, so the cancellation target -B4/D1 is positive, unlike c3/b.
// The pure seventh term c3*(b B4+D1 c3) is nonzero. Quartic shear has
// pure ninth term D1 and needs no extra target. The integer square
// exponents are 7(h-t)-.00005 and 9(h-t)-.00005. Choose such an eligible
// point to center each nonempty count interval on the original component.
// The two budgets below cover .157562<=h<=.1578, with r=.150 for constant D
// or .149 for linear D at the left edge, slope -1.04 in each case.
//
// Five near roots for constant D force B=-2D f_{<=4}+small and W7~40D;
// constant D cannot have six roots sufficiently close, since U5~ -12D.
// The linear-D six-root direction above gives W7~(52/3)D1. These
// seventh coefficients are small perturbations of nonzero multiples of
// the chart norm M. Discarding root neighborhoods and the relative
// derivative sublevels (length O(X^{-r-.00002})) by the above counts
// gives s<=r and E<=7(r+.00002)-v<.215. For linear D remove only the
// eligible observations in these sublevels and choose eligible centers.
// With E<.215 and s<=.096 use the root-free circle R=.097, degree-six
// Taylor bound on W; otherwise either u<=.08 or the outside pair product
// exponent is <.039. The old one-/two-pole tests below pass on the widened
// h,p and z<=.175 (the raw eight-column stop). No stage-width root survives.
//
// The same linear-D degree-seven and low-product conclusion applies at
// five-root centers with |W7|>=epsilon0 M for a fixed epsilon0, after
// choosing the disk small in terms of epsilon0. In normalized coordinates
// B4-4D1 = -(40D0-16D1)/4 + o(M) and W7=40D0-16D1+o(M) in the
// zero-radius limiting jets. The cancellation target misses the cubic
// Taylor coefficient by a fixed normalized margin. Near the cancellation
// line W7 small, W8 need not be small; this file does not count that sector.
// The constant-D sectors below five roots are checked separately.
// Remaining genuinely linear-D sectors are not closed.
"use strict";

const Q=1000000000n,H0=157562000n;
const ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
const T=p=>p*(Q-2n*p);
function verify(R,S,kDegree,H1){
 let n=0,lo=Q,types=[0,0,0];
 for(let h=H0;h<H1;h+=10000n){
  const H=min(H1,h+10000n),rlo=R-S*(H-H0)/100n-1n,rhi=R-S*(h-H0)/100n+1n;
  const Plo=Q-ceil(5010n*H,1000n)-1000n,Phi=ceil(4010n*H,3000n)+1000n;
  for(let p=Plo;p<Phi;p+=20000n){
   const P=min(p+20000n,Phi),g0=h-ceil(T(P),Q-H)-100n,g1=H-T(p)/(Q-h)-100n;
   const a0=p-rhi,a1=P-rlo,j0=7n*g0-50000n,j1=7n*g1-50000n,k0=kDegree*g0-50000n,k1=kDegree*g1-50000n;
   const common={
    horizontal:a0, roundJ:j0-a1,roundK:k0-a1,positiveB:6n*p-Q,
    c3sign:Q-2n*P-3n*rhi-j1,tail4:k0-4n*P+5n*rlo,strip4:k0-4n*P-H+Q,
    strip3:Q-H-4n*rhi,den3:j0-Q+2n*p+4n*rlo
   };
   for(const [key,v] of Object.entries(common))if(v<=0n)throw Error(key+" "+[h,H,p,P,v]);
   else lo=min(v,lo);
   if(k0>=3n*a1&&k0>Q-2n*p-4n*rlo)types[0]++;
   else if(j0>=2n*a1&&2n*j0>3n*a1+Q-2n*p-4n*rlo)types[1]++;
   else if(j1<2n*a0&&k1<4n*a0&&2n*j0+k0>Q+3n*P-9n*rlo)types[2]++;
   else throw Error("shear "+[h,H,p,P,2n*j0+k0-Q-3n*P+9n*rlo]);
   n++;
  }
 }
 return {n,types,lo:String(lo)};
}

console.log({constantD:verify(150000000n,104n,8n,157800000n),
             linearDSixRoots:verify(149000000n,104n,9n,157800000n)});
const mul=(a,b,j)=>Array.from({length:j+1},(_,i)=>(a[i]||0n)*(b[j-i]||0n)).reduce((x,y)=>x+y,0n);
const f=Array.from({length:11},(_,j)=>BigInt((j%2?-1:1)*(j+1)));
function limiting(D,j){
 const B=Array.from({length:5},(_,i)=>-2n*mul(D,f,i));
 const f2=f.map((_,i)=>mul(f,f,i));
 return {B,W:mul(B,f,j)+mul(D,f2,j)};
}
const k0=limiting([1n],7),k1=limiting([5n,6n],7);
if(k0.W!==40n||k1.W!==104n||k1.B[4]!==-2n||mul([5n,6n],f,5)!==0n)throw Error("leading jets");
for(const h of [157562000n,157800000n]){
 const p=4n*h/3n+530001n,v=Q-h,z=h-50000n,Z=175000000n,R=97000000n;
 const top=(3n*Q+7n*p-2n*v+15n)/16n+50000n;
 if(!(4n*top<v&&v<5n*top&&top<Z&&2n*z-p>R&&7n*R-430000000n>300000n
    &&v-215000000n-6n*(Z-R)>300000n))throw Error("low-total disk");
 if(7n*(150020000n-104n*(h-H0)/100n)-v>=215000000n)throw Error("low-total cap");
}
console.log("jet identities and low-total bounds passed");

// check_one_pole_slow_others.js
;(()=>{
const Q=12000000n, C=1920000n, mu=600n, U=960000n, gap=12000n;
let least=1,count=0;
for(const [h,z] of [[1890744n,1890144n],[1893600n,1893000n],[1890744n,2100000n],[1893600n,2100000n]])for(const s of [1092000n,z]){
 const v=Q-h,p=4n*h/3n+6360n,A=6n*z-v-s+C;
 const R=[U+gap,A/4n+gap,2n*C/5n+gap].reduce((a,b)=>a>b?a:b);
 if(A%4n!==0n||!(s>R&&R>U&&6n*z-v-s+C-4n*R+6n*mu<0n&&2n*C-5n*R+6n*mu<0n))throw Error("large circle");
 const g=v-6n*(z-s),d=6n*s-C;
 const beta=(g<d?g:d)-s-C-8n*mu;
 if(!(beta>0n))throw Error("small circle");
 const H=2n*(s-R)+beta,M=(2n*z-R-p)*H-2n*(s-R)**2n;
 if(M<=0n)throw Error("margin");
 least=Math.min(least,Number(M)/Number(Q*H));count++;
}
const cap3=1986000n,v=Q-cap3,p=4n*cap3/3n+12n,Z=2160000n;
if(!(16n*Z+2n*v>3n*Q+7n*p&&6n*(Z+mu)-v<1280400n+C))throw Error("cap three arithmetic");
console.log({count,least});

})();

// check_balanced_intermediate_poles.js
;(()=>{
const Q=6000000n, B=240000n, mu=300n, d=24000n, smin=546000n, split=720000n;
let count=0,min=1;
const hs=[[945372n,945072n],[946800n,946500n],[945372n,1050000n],[946800n,1050000n]];
for(const [h,z] of hs)for(const K of [6n,7n])for(const s of K===6n?[smin,split]:[split,z]){
 const v=Q-h,p=4n*h/3n+3180n,u=s-d;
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
const hz=[[945372n,945072n],[946800n,946500n],[945372n,1050000n],[946800n,1050000n]];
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
  const v=Q-h,p=4n*h/3n+3180n,r0=3n*z-(v+s+u-B)/2n+6000n,R=r0>B?r0:B;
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
    if(1000n*N<=3n*8n*Q*d*d)throw Error("margin");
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