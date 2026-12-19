// Erdős dot 2, #145. Unequal-box gain and a real obstruction in the
// hardest linear-D four-root sector of the 4.005 draft.
//
// Unequal box. The cubic residual of degree at least five has either
// the pure monomial x^7 or (if it cancels) the mixed monomial x^4 Z.
// For x,Z scales X^a,X^j and j<3a either has weight >=4a+j.
// The affine version of the Heath-Brown unequal-box bound therefore
// gives X^(a*j/(4a+j)+o(1)), rather than X^(j/5+o(1)). In the active
// inequalities a>g=h-t, so a*j/(4a+j)<g is exact. Raising j to
// (103/20)(h-t)-.00005 still meets this inequality and lets r fall
// from .15430 to .15385 at the left edge of the new cap. Nothing
// changes for the degree-nine quartic target. This r directly applies
// to all B4!=0 and genuinely linear D at .157562<=h<=.1578.
//
// A real obstruction. Use D=20+t+25w, choose U0=25t, U1=U2=U3=0,
// put B4=100-50t, and choose B0..B3 accordingly. Take A to cancel
// the first seven jets W0..W6. The identities below give W7=W8=0,
// U4=100-40t, and W9=25+O(t), so the generic ninth-jet case is real.
// For t=-lambda^4, lambda=X^(-.136), the rescaled U(lambda*x)/lambda^4
// tends to -25+100*x^4, giving four close roots all radius comparable
// to lambda. With L=X^(-.157562), on [L/2,L], W>0 and U<0,
// and the small quadratic correction to f is positive of size
// O(X^(-9*.157562+4*.136))=o(X^(-(1-.157562))).
// It remains inside the one-sided real strip. This gives no integer point.
// Both leading pure coefficients of the cubic shear can also cancel
// over the reals with errors far *smaller* than the available precision:
// eps3=2t makes C7=0; eps2=(-7U0+D0 eps3^2)/B4 makes C6=0.
// Both errors are O(lambda^4). Hence a universal pure-degree-six or
// seven argument from only these normalized jet/precision inequalities
// is impossible. It needs integer divisibility, extra structure, or
// a determinant for the remaining high-total four-root pattern.
"use strict";
;(()=>{
const f=n=>n<0?0n:BigInt((n%2?-1:1)*(n+1)),g=n=>n<0?0n:BigInt((n%2?-1:1)*(n+1)*(n+2)*(n+3)/6);
const dot=(a,F,k)=>a.reduce((r,x,i)=>r+x*F(k-i),0n);
function jets(t){
 const D=[20n+t,25n],B=[25n*t,...[0n,0n,0n]].map((u,j)=>u-2n*dot(D,f,j)).concat([100n-50n*t]);
 const U4=B[4]+2n*dot(D,f,4);
 const W7=dot(B,f,7)+dot(D,g,7),W8=dot(B,f,8)+dot(D,g,8),W9=dot(B,f,9)+dot(D,g,9);
 return {D,B,U4,W7,W8,W9};
}
for(const t of [0n,1n,-1n]){
 const x=jets(t);
 if(x.W7!==0n||x.W8!==0n||x.U4!==100n-40n*t)throw Error("jet identity");
 if(t===0n&&x.W9!==25n)throw Error("nonzero ninth jet");
 const eps3=2n*t,eps2Numer=-175n*t+x.D[0]*eps3**2n;
 if(x.B[4]+x.D[1]*(-4n+eps3)!==0n||-175n*t+x.D[0]*eps3**2n-eps2Numer!==0n)
  throw Error("pure terms");
}
if(10n*157562n-4n*136000n<=1000000n)throw Error("one-sided error exponent");
console.log("checked cancellation identities and real-strip exponent");
})();

;(()=>{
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
   const a0=p-rhi,a1=P-rlo,j0=103n*g0/20n-50000n,j1=ceil(103n*g1,20n)-50000n,k0=kDegree*g0-50000n,k1=kDegree*g1-50000n;
   const common={
    horizontal:a0, roundJ:j0-a1,roundK:k0-a1,positiveB:6n*p-Q,
    c3sign:Q-2n*P-3n*rhi-j1,tail4:k0-4n*P+5n*rlo,strip4:k0-4n*P-H+Q,
    strip3:Q-H-4n*rhi,weight:a1*(4n*g0-j1)+g0*j1,degreeWeight:3n*a0-j1,den3:j0-Q+2n*p+4n*rlo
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

console.log(verify(153850000n,104n,9n,157800000n));
})();
