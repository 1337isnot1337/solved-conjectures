// Exact exponent checks for quartic-target dual shears on constant-D components.
"use strict";
const Q=1000000000n,H0=157890000n,H1=162500000n,P0=205000000n;
const ceil=(x,d)=>(x+d-1n)/d,min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const tnum=p=>p*(Q-2n*p);
for(const [m,R,S] of [[6n,152250000n,85n]]){
 for (const [off,pen] of [[0n,400000n],[3000000n,4000000n],[4000000n,10000000n]]){
 let count=0,least=Q;
 for(let h=H0;h<H1;h+=10000n){
  const H=min(h+10000n,H1),Pmax=ceil(4n*H,3n)+1000n-off,rlo=(100n*R-S*(H-H0))/100n,rhi=ceil(100n*R-S*(h-H0),100n);
  for(let p=Q-5n*H-1000n;p<Pmax;p+=20000n){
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
   else throw Error('no shear at '+[m,h,H,p,P,2n*alo-jhi,4n*alo-khi].map(String));
   for(const [key,v] of Object.entries(margins)){if(v<=0n)throw Error(key+" "+[m,h,H,p,P,v].map(String));least=min(least,v);}
   count++;
  }
 }
 console.log({degree:Number(m),count,off:String(off),pen:String(pen),minimumScaled:String(least)});
}

}

const chordNodes=[[2436000n,1718283n],[2472000n,1726064n],[2508000n,1733331n],[2544000n,1740086n],[2604000n,1750203n]];
const W=12000000n,H=1894680n;
for(const [p,t] of chordNodes)if(p*(W-2n*p)<t*(W-H))throw Error("chord endpoint");
for(const [p] of [chordNodes[0],chordNodes.at(-1)])if(1000n*p*(W-2n*p)<169n*(W-H)**2n)throw Error("derivative");
console.log("affine Taylor-exponent lower bound checked");