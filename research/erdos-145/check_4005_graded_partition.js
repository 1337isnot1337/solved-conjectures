// Erdős dot 2, #145. A simpler partition after the three-family shear.
// At each center try the local radius-r6 fit. If a target of degree at
// least six is available in its budget, use the r6 neighborhoods and
// count these centers once per original component. Otherwise use a
// doubly cancelling cubic target; quartic fits cannot be exceptional.
// The three-family coordinate costs apply to all those residual centers
// because gamma=c3/b and the cubic fit gives gamma~alpha, independently
// of the primitive common denominator. No lower-denominator split is
// needed for this route. Apply the weaker radius-r5 derivative and root
// bounds to them. Their rational mixed support can still use a global
// cap on b0 plus the older sharper local ell2,ell3 cuts.
// This file certifies the new global b0 cap only. The combined contour
// cover on the resulting two branches is not yet complete.
"use strict";
const Q=1000000000n,H0=157562000n,H1=157732000n,ce=(x,k)=>(x+k-1n)/k,mn=(x,y)=>x<y?x:y;
let count=0,maxHeight=0n;
for(let h=H0;h<H1;h+=5000n){
 const H=mn(H1,h+5000n),Plo=Q-ce(5010n*H,1000n)-1000n,Phi=ce(4010n*H,3000n)+1000n;
 const rhi=151400000n-26n*(h-H0)/25n+1n;
 for(let p=Plo;p<Phi;p+=10000n){
  const P=mn(Phi,p+10000n),t=p*(Q-2n*p)/(Q-h)+100n;
  const jUpper=6n*(H-t)-50000n;
  const cap=jUpper-Q+2n*P+4n*rhi;
  if(cap>maxHeight)maxHeight=cap;count++;
 }
}
if(maxHeight>=107000000n)throw Error("height cap");
console.log({count,maxHeight:Number(maxHeight)/Number(Q)});
