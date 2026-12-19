// Exact exponent checks for quartic-target dual shears on constant-D components.
"use strict";
const Q=1000000000n,H0=157694500n,H1=162500000n,P0=205000000n;
const ceil=(x,d)=>(x+d-1n)/d,min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const tnum=p=>p*(Q-2n*p);
for(const [m,R,S] of [[6n,152450000n,85n]]){
 for (const [off,pen] of [[0n,400000n],[2490000n,2800000n],[2990000n,7500000n],[3990000n,10000000n],[4990000n,14000000n]]){
 let count=0,least=Q,rects=0;
 for(let h=H0;h<H1;h+=10000n){
  const H=min(h+10000n,H1),Pmax=ceil(4006n*H,3000n)+1000n-off,rlo=(100n*R-S*(H-157890000n))/100n,rhi=ceil(100n*R-S*(h-157890000n),100n);
  for(let p=Q-ceil(5006n*H,1000n)-1000n;p<Pmax;p+=20000n){
   const P=min(p+20000n,Pmax),tlo=tnum(p)/(Q-h)+100n,thi=ceil(tnum(P),Q-H)+100n;
   const glo=h-thi,ghi=H-tlo,alo=p-rhi,ahi=P-rlo;
   const jlo=m*glo-pen,jhi=m*ghi-pen,klo=8n*glo-30000n,khi=8n*ghi-30000n;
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
 console.log({degree:Number(m),count,off:String(off),pen:String(pen),minimumScaled:String(least)});
}

}
// Verify the outward-rounded chord lower bound used in the exponent polytopes.
const W=12000000n,H=1892334n;
const points=[2436000n,2472000n,2508000n,2544000n,2604000n];
for(const p of points){
 const f=p*(W-2n*p), y=f/(W-H);
 if(!(y*(W-H)<=f&&(y+1n)*(W-H)>f))throw Error("chord coefficient");
 if(1000n*f<169n*(W-H)**2n)throw Error("derivative bound");
}
