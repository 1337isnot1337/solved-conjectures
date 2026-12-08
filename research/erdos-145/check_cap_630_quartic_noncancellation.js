"use strict";
const Q=1000000000n,H0=157890000n,H1=162500000n,step=5000n;
let best=Q,n=0;
for(let h=H0;h<H1;h+=step){
 const H=h+step<H1?h+step:H1;
 const p0=Q-5n*H-1000n,p1=203750000n+13n*(h-159250000n)/4n;
 // For h below .15925 the second line is still a valid lower bound;
 // integer division truncation is guarded by one scaled unit.
 const p=p0>p1-1n?p0:p1-1n,t=p*(Q-2n*p)/(Q-h)+100n;
 const j=4n*(H-t)-30000n,r4=(100n*158150000n-58n*(h-H0)+99n)/100n;
 const r3p=(100n*162922000n-45n*(h-H0)+99n)/100n,E=8n*r3p-Q+H;
 const margin2=6n*p-E-2n*j-4n*r4;
 if(margin2<=500000n)throw Error([h,H,margin2].map(String));
 if(margin2<best)best=margin2;n++;
}
console.log({n,twiceMinimumScaled:String(best)});
