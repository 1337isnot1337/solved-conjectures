// Erdős dot 2, #145. Integer uniqueness in the symmetric four-root
// cancellation pattern of the new B4!=0 linear-D cap. A partial lemma,
// not a bound for every four-root configuration at 4.005.
//
// At a stage center d_* an order-six cubic budget uses j=6(h-t)-.00005
// and r=.1514-1.04(h-.157562); its fallback b<<X^(j-c4), c4=1-2p-4r.
// Suppose simultaneous cancellation C7=C6=0, and the center has the
// normalized U0,U1,U2,U3,W6,W7 all O(M X^(-.268)), and W8=o(M).
// These hypotheses include the real symmetric obstruction's limiting
// jet sizes (where it was possible to cancel both leading terms over R).
// As in check_4005_linear_cancellation.js, C7=0 gives the exact
// eps3 identity and W8=o(M) gives |D1|~M and |B4|~M in normalized units.
// Thus eps3=O(X^(-.268)), and using C6=0 in its exact identity gives
// eps2=O(X^(-.268)) too. The actual integer coefficients now satisfy
// 4c2+3d_*c3 = (b Q0/d_*^2)(4eps2+3eps3) = o(1) since
// j-2p+4r < .267. It is zero, not merely small.
//
// Write A6,B4,B3,D1,D0 for the RAW coefficients in unshifted d.
// Then c3/b=-B4/D1 and c2/b=(3d_*/4)B4/D1. Insert these into C6,
// with centered raw B3'=B3+4B4*d_* and D0'=D0+D1*d_*. After clearing:
//    15 d_* D1 B4^2 = 4 D1^2 A6 - 4 D1 B4 B3 + 4 D0 B4^2.
// In particular there is at most one possible integer center per original
// irreducible component of a first block (B4 and D1 nonzero). Apart
// from this point, the cubic alternative has degree at least six for
// ALL of the small-jet centers of this type. A point is uniquely
// determined by its integer abscissa in these strips because d^2>H.
// Removing the unique center costs only O(X^t) overall; choose any
// remaining eligible center on each nonempty counting interval.
// The lemma does not force the U3 cancellation in a general quartet,
// so the nonsymmetric high-total configurations are still unresolved.
"use strict";
const Q=1000000000n,h0=157562000n,h1=157800000n;
const p=Q-(5010n*h1+999n)/1000n-1000n;
const t=p*(Q-2n*p)/(Q-h0)+100n,j=6n*(h1-t)-50000n;
const exponent=j-2n*p+4n*151400000n;
if(exponent>=267000000n)throw Error("integer forcing exponent");
let count=0;
for(let B4 of [-3n,2n,3n])for(let D1 of [-3n,2n,5n])for(let d of [1n,2n,6n,9n])
for(let A6 of [-13n,0n,4n])for(let B3 of [-11n,0n,5n])for(let D0 of [-3n,0n,2n]){
 // b chosen to clear denominators; c3/b=-B4/D1, c2/b=3d B4/(4D1).
 const b=4n*D1,c3=-4n*B4,c2=3n*d*B4;
 const C7=b*B4*c3+D1*c3*c3;
 const C6=b*b*A6+b*(B3+4n*B4*d)*c3+b*B4*c2+(D0+D1*d)*c3*c3+2n*D1*c3*c2;
 const rhs=4n*D1*D1*A6-4n*D1*B4*B3+4n*D0*B4*B4-15n*d*D1*B4*B4;
 if(C7!==0n||4n*c2+3n*d*c3!==0n||C6!==4n*rhs)throw Error("exact identity");
 count++;
}
console.log({identities:count,forcingExponent:Number(exponent)/Number(Q)});
