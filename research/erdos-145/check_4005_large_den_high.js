// Erdős dot 2, #145. Large-denominator four-root reduction.
// On the component-wide large-denominator branch ell>=.0941 use
// r*=.1534-1.04(h-.157562) and the nine relative jet deletions.
// Survivors satisfy E<=.538342, s<=.1534. If E>.520342 the radius-r6
// count, once it is applicable at an eligible center, removes them:
// its nine-jet cap is E<=.520342. Below we show that the only high-E
// centers not eligible for that count have both u-w and w-a <=.0001.
// Eligibility is a local predicate at a center after r* deletion.
// Choose an eligible center per occupied short cell, count once per
// original component, and remove the r6 derivative/root neighborhoods;
// no assumption that all centers have the same analytic regime is needed.
//
// Indeed for a single short cubic fitting at r6, if neither C7 nor C6
// survives, use the denominator bounds from the two jet tests.
// If w-a>.0001, the unique outermost root forces |eps3|~X^(-a)
// since q7>a. Then ell<=j6+2p+3r6-1+a<.0941, impossible.
// If w-a<=.0001 and u-w>.0001, use the dominant U2 sector.
// Put B=w+a. In this range q7>B, q8>a and q6>B, hence e=B,c=a
// in the error estimate from check_4005_linear_cancellation.js.
// Since 3a>B with power slack, double cancellation would imply
// ell<=j6+2p+2r6-1+B<.0941, again impossible.
// If the fourth-degree target was available there was no cancellation
// obstruction at all. The remaining high-E contour problem has three
// tightly clustered slowest poles (not four unconstrained poles).
"use strict";
const Q=1000000000n,V=842200000n,R=153420000n,H=520342000n,E=538342000n;
const S=153400000n,A=E/4n+1n,Amin=H-3n*S,B=E/2n,eps=100000n;
const p=210930000n,j=79932000n,r6=151400000n,ell=94100000n;
const q=(k)=>V+H-k*R;
if(!(Amin>2n*eps&&q(6n)>B+eps&&q(7n)>B+eps&&q(8n)>A+eps&&
   j+2n*p+3n*r6-Q+A<ell-eps&&j+2n*p+2n*r6-Q+B<ell-eps))throw Error("large-denominator separation");
console.log({aLower:Number(Amin)/Number(Q),aUpper:Number(A)/Number(Q),BUpper:Number(B)/Number(Q),
  ell2:Number(j+2n*p+2n*r6-Q+B)/Number(Q),ell3:Number(j+2n*p+3n*r6-Q+A)/Number(Q)});
