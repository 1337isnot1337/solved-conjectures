// Stable root-free sheared determinant sector and two affine p bounds.
"use strict";
const D=6000000000000n,h0=157890000n;
for(const H of [h0,162500000n]){
 const h=H*6000n,p0=D-5n*h-6000000n,p1=4n*h/3n+6000000n;
 const z=h-300000000n,v=D-h,R=116000000n*6000n,rp=162922000n*6000n-45n*(h-h0*6000n)/100n;
 const E=8n*rp-v,w1=v-7n*(rp-R),w2=8n*R-E,J=6n*(z-R);
 if(!(w1>E&&w2>E&&J>2n*(p1-R)&&J>D-2n*p0-3n*R&&J>D-2n*p0-w1&&J>D-2n*p0-w2))throw Error("root-free margin");
}
// Primitive A6 height: at the lower bracket crossing both the value and
// the upper derivative along the line p=.20375+3.25(h-.15925) are negative.
const h=159249800n*6000n,p=203750000n*6000n,v=D-h,eta=D/10000000n;
if(!((3n*D+9n*p-52n*h+79n*eta)*v+24n*p*(D-2n*p)<0n))throw Error("primitive-height endpoint");
// L_A'=9p'+24[p(1-2p)/v^2+p'(1-4p)/v]-52, using p'>0.
const vm=837500000n*6000n,pm=203749000n*6000n;
if(!((9n*13n-52n*4n)*vm*vm+12n*D*D+24n*13n*(D-4n*pm)*vm<0n))throw Error("primitive-height derivative");
console.log("exact stable root-free and primitive-height comparisons passed");
