// Stable root-free sheared determinant sector and two affine p bounds.
"use strict";
const D=6000000000000n,h0=157694500n;
for(const [H,useHeight] of [[h0,false],[159130000n,false],[159130000n,true],[162500000n,true]]){
 const h=H*6000n,p0=useHeight?(13n*h/4n-313812500n*6000n):D-5n*h-5856000000n,p1=4n*h/3n+1956000000n;
 const z=h-300000000n,v=D-h,R=116000000n*6000n,rp=163102000n*6000n-45n*(h-157890000n*6000n)/100n;
 const E=8n*rp-v,w1=v-7n*(rp-R),w2=8n*R-E,J=6n*(z-R);
 if(!(w1>E&&w2>E&&J>2n*(p1-R)&&J>D-2n*p0-3n*R&&J>D-2n*p0-w1&&J>D-2n*p0-w2))throw Error("root-free margin");
}
// Primitive height bound at p=(13/4)h - .3138125.
// Multiply the exponent L_A by 16 D^2 (1-h); evaluate its parabola.
const Q=1000000000n,eta=100n,low=157694500n,high=162500000n;
function poly(h){
 const p4=13n*h-1255250000n;
 return (48n*Q+36n*p4-832n*h+1264n*eta)*(Q-h)+24n*p4*(4n*Q-2n*p4);
}
const cc=poly(0n),aa=(poly(1n)+poly(-1n))/2n-cc,bb=(poly(1n)-poly(-1n))/2n;
if(!(aa<0n&&4n*aa*cc>bb*bb))throw Error("height maximum");
for(const h of [low,high]){
 const p4=13n*h-1255250000n,v=Q-h;
 const num=p4*(4n*Q-2n*p4)+16n*eta*v;
 if(!(5n*num<16n*v*v && 6n*num>16n*v*v))throw Error("height Taylor weights");
}
// 6t>v on the height line follows by concavity of 6*num-16v^2;
// 5t<v follows from p(1-2p)<=1/8 and v>=.8375.
console.log("root-free and global primitive-height comparisons passed");
