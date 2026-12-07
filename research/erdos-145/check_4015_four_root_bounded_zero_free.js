// Erdős dot 2, #145. Bounded-contour zero-free check for all four-root layouts.
// No seventh-jet root-sum cap and no separation between outer roots is assumed.
"use strict";
const S=244800n,Q=576000000n*S,mu=2880n*S;
const min=(a,b)=>a<b?a:b;
let total=0,data=Q,interp=Q;
for(const h of [92741760n*S,93646080n*S]){
  const v=Q-h,p=403n*h/300n+576n*S,Z=(4n*Q+6n*p+4n*h)/34n+mu;
  if(!(4n*Z<v&&v<5n*Z))throw Error("12-column terminal ordering");
  for(const z of [h-mu,Z]){
    const T=2n*z-p-57600n*S;
    const dataMargin=v-4n*T-7n*(z-T)-7n*mu;
    const interpMargin=z-T-7n*mu;
    if(T<=0n||dataMargin<=0n||interpMargin<=0n||4n*T>=v)throw Error("zero-free");
    data=min(data,dataMargin); interp=min(interp,interpMargin); total++;
  }
}
console.log({zeroFreeEndpoints:total,minDataMargin:Number(data)/Number(Q),minInterpolationMargin:Number(interp)/Number(Q)});
