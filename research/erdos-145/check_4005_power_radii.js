// Erdős dot 2, #145. Tighten the generic degree-five and degree-six radii.
// Only the shear budgets are certified, not the contour proof. Use
// r5=.15543-.72(h-.15789) and r6=.15255-.85(h-.15789); stronger square
// precision still uses the .15265 radius in check_4005_constant_replays.js.
// Even with these radii the old quintic contour chooser is incomplete.
// In exponent units 1/12000000 its first stopped box is bounded by
// [1890744,1890732,1821783,576545,4834885,1198] and
// [1890745,1890733,1821784,576547,4834888,1200] (h,z,s,s-u,E,w-a).
// This is an exact-flag failure near h0, not a counterexample to a bound.
// Widened order 4.005. The degree-four option uses an extra linear-error
// coordinate when the square-box budgets fail. Then j_R<a controls all
// three lower-coefficient errors without rounding any except the intercept.
// The surviving dual vector has zero coefficient on the added coordinate;
// its section covolume is O(X^(1+4p-10r-3j_R-k)). In the integer rectangle
// (x,Z) of exponents (a,j_R), degree at least four and constant coefficient
// of Z^2 imply a monomial x^4 or x^3 Z or a still larger weighted term.
// The Heath-Brown unequal-box exponent is at most a*j_R/(3a+j_R).
// This improves the radius cost near the bottom compared with forcing j>=a.
// For the six-degree-eligible square-leading branch see the separate budgets.
// Exact exponent checks for quartic-target dual shears on constant-D components.
"use strict";
const Q=1000000000n,H0=157562000n,H1=162580000n,P0=205000000n;
const ceil=(x,d)=>(x+d-1n)/d,min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const tnum=p=>p*(Q-2n*p);
for(const [m,R,S] of [[5n,155430000n,72n],[6n,152550000n,85n]]){
 let count=0,least=Q,rects=0;
 for(let h=H0;h<H1;h+=10000n){
  const H=min(h+10000n,H1),Pmax=ceil(4010n*H,3000n)+1000n,rlo=(100n*R-S*(H-157890000n))/100n,rhi=ceil(100n*R-S*(h-157890000n),100n);
  for(let p=Q-ceil(5010n*H,1000n)-1000n;p<Pmax;p+=20000n){
   const P=min(p+20000n,Pmax),tlo=tnum(p)/(Q-h)+100n,thi=ceil(tnum(P),Q-H)+100n;
   const glo=h-thi,ghi=H-tlo,alo=p-rhi,ahi=P-rlo;
   const jlo=m*glo-30000n,jhi=m*ghi-30000n,klo=8n*glo-30000n,khi=8n*ghi-30000n;
   const margins={
    A:alo,cubicRounding:jlo-ahi,quarticRounding:klo-ahi,cubicDenominator:jlo-(Q-2n*p-4n*rlo),reciprocal:6n*p-Q,
    quarticTail:klo-4n*P+5n*rlo,quarticStrip:klo-4n*P-H+Q,
    dualSection:2n*jlo+klo-(Q+3n*P-9n*rlo),cubicStrip:Q-H-4n*rhi};
   if(klo>=3n*ahi && klo>Q-2n*p-4n*rlo){/* round all coefficients after pinning the fourth */}
   else if(jlo>=2n*ahi && 2n*jlo>3n*ahi+(Q-2n*p-4n*rlo)){/* round quadratic, approximate cubic alone */}
   else if(2n*alo-jhi+180000n>0n && 4n*alo-khi>0n && margins.dualSection>360000n && margins.cubicRounding>180000n && margins.cubicDenominator>180000n){/* tighten j in the three-dimensional fallback */}
   else if(m===4n){
     const jl=min(4n*glo-160000n,alo-10000n),jh=min(4n*ghi-160000n,ahi-10000n);
     if(!(jl>0n&&jl>Q-2n*p-4n*rlo&&4n*alo>khi&&
          3n*jl+klo>Q+4n*P-10n*rlo&&ahi*jh<glo*(3n*ahi+jh)&&
          margins.A>0n&&margins.quarticRounding>0n&&margins.reciprocal>0n&&margins.quarticTail>0n&&margins.quarticStrip>0n&&margins.cubicStrip>0n))
       throw Error("no rectangular shear "+[h,H,p,P,jl,jh,3n*jl+klo-(Q+4n*P-10n*rlo),ahi*jh-glo*(3n*ahi+jh)]);
     count++;rects++;continue;
   }
   else throw Error('no shear at '+[m,h,H,p,P,2n*alo-jhi,4n*alo-khi].map(String));
   for(const [key,v] of Object.entries(margins)){if(v<=0n)throw Error(key+" "+[m,h,H,p,P,v].map(String));least=min(least,v);}
   count++;
  }
 }
 console.log({degree:Number(m),count,rects,minimumScaled:String(least)});
}
