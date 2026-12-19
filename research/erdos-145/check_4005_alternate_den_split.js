// Alternative split only: large-denominator radius .15315 lowers the four-root E cap to .536092.
// The low-denominator side must be rechecked at the larger .0955 ceiling.
// Erdős dot 2, #145. A second-minimum dichotomy for the new
// genuinely linear-D, B4!=0 four-root branch (comparison 4.005).
//
// The doubly cancelling cubic coefficients (C7=C6=0) form ONE rational
// line in (b,c2,c3). With raw, unshifted B3,D0, define
//  gamma3=-B4/D1,
//  C=A6/B4-B3/D1+D0*B4/D1^2,
//  gamma2(d_*)=C+3*d_* gamma3.
// Indeed C7=0 gives c3/b=gamma3. Substitute in C6=0 to get
// c2/b=A6/B4-B3'(d_*)/D1+D0'(d_*)*B4/D1^2=gamma2(d_*).
// For integer d_* the primitive denominator b0 is independent of the
// center: b*gamma3 and b*gamma2(d_*) integral iff b*gamma3 and b*C
// are integral. Thus ell=log_X b0 is a property of the fixed component,
// not of the chosen lattice point or the stage.
//
// Use degree-six tentative j=6(h-t)-.00005, degree-nine k=9(h-t)-.00005,
// and r*=.15315-1.04(h-.157562). If no quartic affine target fits,
// the usual cubic dual section is rank two, of covolume
// O(X^(1+3p-9r*-2j-k)). Assume every cubic vector in the unit ball
// cancels both coefficients; there is a nonzero such vector by
// Minkowski since the section volume tends to zero. Its shortest
// vector has length >= b0/X^(j-c4), c4=1-2p-4r*, because the first
// normalized coordinate is b/X^(j-c4). Minkowski's second theorem
// gives a second independent vector of length
// O(X^(5p-5r*-j-k-ell)). The exact check below gives a supremum
// strictly below .0955 for 5p-5r*-j-k on the whole sliver.
// Therefore if ell>=.0955, the second vector is inside the unit ball,
// and the two vectors cannot both lie on the single cancellation line.
// The integer transform then has degree at least six and all bounds
// for the r* point count apply. Both vectors have nonzero denominator
// because j<2(p-r*); the quartic alternative has degree nine as usual.
//
// Consequently components split without choosing a new center type:
//   * ell >= .0955: r* works on the whole original component. Relative
//     derivative deletion through nine yields s<=r*, E<=9(r*+.00002)-v
//     in the four-root branch (at least one of W7,W8,W9 comparable).
//   * ell < .0955: a doubly-cancelling shear at ANY reasonable radius
//     possesses a primitive common denominator with this new smaller
//     absolute height, usable in the mixed-support rational determinant.
// This still needs a contour certificate on the full remaining domain.
// It does not assert a complete 4.005 strip or a higher moment theorem.
"use strict";
const Q=1000000000n,H0=157562000n;
const ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
const T=p=>p*(Q-2n*p);
function verify(R,S,kDegree,H1){
 let n=0,lo=Q,maxSecond=-Q,types=[0,0,0];
 for(let h=H0;h<H1;h+=10000n){
  const H=min(H1,h+10000n),rlo=R-S*(H-H0)/100n-1n,rhi=R-S*(h-H0)/100n+1n;
  const Plo=Q-ceil(5010n*H,1000n)-1000n,Phi=ceil(4010n*H,3000n)+1000n;
  for(let p=Plo;p<Phi;p+=20000n){
   const P=min(p+20000n,Phi),g0=h-ceil(T(P),Q-H)-100n,g1=H-T(p)/(Q-h)-100n;
   const a0=p-rhi,a1=P-rlo,j0=6n*g0-50000n,j1=6n*g1-50000n,k0=kDegree*g0-50000n,k1=kDegree*g1-50000n;
   const bSecond=5n*P-5n*rlo-j0-k0;
   if(bSecond>maxSecond)maxSecond=bSecond;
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
 return {n,types,lo:String(lo),maxSecond:String(maxSecond)};
}


const out=verify(153150000n,104n,9n,157800000n);
if(BigInt(out.maxSecond)>=95500000n)throw Error("second-minimum cutoff");
const h0=157562000n;
if(!(9n*153420000n-Q+h0<539000000n))throw Error("new E cap");
console.log(out);
