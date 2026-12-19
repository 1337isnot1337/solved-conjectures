// Exact outward interval arithmetic for the cubic/quartic shear dichotomy.
// Run with Node. No oracle or floating-point decisions.
"use strict";
const Q=1000000000n, mu=1000n, slack=50000n;
const H0=157890000n,H1=160200000n,PH=207000000n,stepH=20000n,stepP=25000n;
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const ceil=(a,b)=>(a+b-1n)/b; // all uses have nonnegative numerator
const rNum=h=>25n*147800000n-26n*(h-H0);
const tNum=p=>p*(Q-2n*p);
let count=0,small=1n<<62n,ordinary=0,dual=0;
function verify(a,b,c,d,isLow){
 const t0=tNum(c)/(Q-a)+100n,t1=ceil(tNum(d),Q-b)+100n;
 const r0=rNum(b)/25n,r1=ceil(rNum(a),25n);
 const A0=c-r1,A1=d-r0;
 const j0=7n*(a-t1)-slack,j1=7n*(b-t0)-slack;
 const k0=9n*(a-t1)-slack,k1=9n*(b-t0)-slack;
 const m=[
  [t0-140000000n,"relative jet comparison"],
  [A0,"horizontal length"],[j0-A1,"cubic linear rounding"],[k0-A1,"quartic linear rounding"],
  [Q-b-4n*r1,"cubic strip error"],[Q-2n*d-3n*r1-j1,"nonzero cubic coefficient"],
  [4n*A0-k1,"quartic denominator comparable to reciprocal coefficient"],
  [k0-4n*d+5n*r0,"quartic fifth-order tail"],[k0-4n*d-b+Q,"quartic strip error"],
  [2n*j0+k0-Q-3n*d+9n*r0,"dual-section determinant"],
  [j0-Q+2n*c+4n*r0,"cubic denominator bound"],
  [6n*c-Q,"quartic reciprocal grows"],
 ];
 if(isLow){
  m.push([3n*j0-Q-3n*d+9n*r0,"ordinary cubic fit"],[3n*(c+r0)-Q,"nonnegative degree-two precision"],[6n*c-Q,"nonnegative degree-three precision"],[Q-6n*r1,"ordinary cubic dominates linear rounding"]);
  ordinary++;
 }else{
  m.push([2n*A0-j1,"no zero-denominator vector"]);dual++;
 }
 for(const [s,k] of m){if(s<=0n)throw Error(k+" at "+[a,b,c,d,s].map(String));small=min(small,s);}
 count++;
}
for(let a=H0;a<H1;a+=stepH){
 const b=min(a+stepH,H1),lo=Q-5n*b-mu,hi=ceil(4n*b,3n)+mu;
 for(const [start,end,isLow] of [[lo,PH,true],[PH,hi,false]]){
  for(let c=start;c<end;c+=stepP)verify(a,b,c,min(c+stepP,end),isLow);
 }
}
const v0=Q-H0;
for(const [order,threshold] of [[7n,193000000n],[8n,341000000n],[9n,489000000n]])
 if(!(v0+threshold>order*147800000n))throw Error("jet threshold");
if(9n*slack<=0n)throw Error("strict saving");
console.log({count,ordinary,dual,smallestMarginScaled:String(small)});
