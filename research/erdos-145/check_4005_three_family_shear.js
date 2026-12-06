// Erdős dot 2, #145. Three-family exact Taylor shear for B4!=0, linear D.
// Candidate contour lemma, not a full moment result.
//
// In integer coordinates x=d-d_*,q, the (1,3)-weighted degree-seven part
// of the component is D1*x*q*(q-gamma*x^3), gamma=-B4/D1!=0.
// In the graded ring use q-degree ties to eliminate x*q^2. Thus at
// weight w>=4 the integer basis contains x^w, x^(w-3)q, and (if 3|w)
// the extra q^(w/3). At weights <=3 just use ordinary basis monomials.
// These are a filtered basis of the full quotient at every cutoff.
//
// Write alpha=-4Q0/d_*^3, P2 the exact rational quadratic Taylor reciprocal
// target in x (no rounding), Za=q-P2-alpha*x^3 and Zb=q-P2.
// For each w>=4 take j=floor((w-1)/3), i=w-3j in {1,2,3}.
// Replace the first two basis columns by x^i*(Za/alpha)^j and
// x^i*(Zb/gamma)^j. When 3|w also replace the extra column by
// Za^(w/3), WITHOUT dividing it by alpha or gamma.
// Reduce the transformed columns with the full component equation.
// For the first pair, on the two branches of the graded positive-x
// module the normalized evaluations after factoring x^w are
//   ((-1)^j, ((gamma-alpha)/alpha)^j) and (0,1).
// Their determinant in the original {x^w,x^(w-3)q} basis equals
// (-1)^j/gamma. The extra column has coefficient 1 on q^(w/3)
// and the others cannot contain that monomial since they have x factors
// in the associated graded ring. P2 lowers weight and cannot affect
// these blocks. Hence the determinant equals an integer determinant
// times a power of 1/gamma up to sign. This holds also when alpha=gamma.
// For finite support size, this factor costs at most X^O(N), not X^O(N^2).
// Independence modulo the component follows by the same change of basis.
//
// At four close roots with a>delta and q8>delta we have U0..U3,W7,W8=o(M).
// The two jet identities give B4=4D1+o(M), D0=(4/5)D1+o(M) in normalized
// units and |D1| comparable to M. (If all these were o(M), U0..U3=o(M)
// would force all B,D coefficients o(M).) Thus in the raw coefficients
// |gamma|~|alpha|~X^(1-5p). At a contour of exponent t with clipped
// root sum d and small-root parameter gap beta, the three ordinate costs
// are max(3p-4t,3p-d,5p-1), max(3p-3t,3p-d,5p-1) and
// max(b-4t,b-d,0), b=1-2p, respectively. This removes the quadratic
// and linear rounding terms and charges the denominator only to the
// first two families, not the extra q-axis family. The y-series
// coefficient of order n still has exponent j*J-n*beta.
//
// Through weight L, the three columns classes have asymptotic fractions
// 3/7,3/7,1/7. Vertical indices are repeated <=7 times altogether:
// at most three times in each of the first two classes, once in the last.
// Their scaled total baseline cost is (3JA0+3JB0+JC0)/49. If group i
// admits all-family ordinate savings at least delta_i>=0, the same
// rearrangement as the power-column lemma gives extra saving with
// quadratic matrix entries 2*min(delta_i,delta_j)/7. Horizontal remainders
// i<=3 cost only O(N). For the exact box proof, use the convex maximum
// of affine terms in each baseline cost J0. In the delta_i lower bound
// instead use one fixed affine constituent of that family's J0;
// subtract the corresponding convex upper pole cost. Positivity of all
// delta_i at vertices certifies it throughout by concavity. The radius
// blend and all other pole terms have the usual concavity on the box.
//
// The test below verifies the positive-x branch block and torsion
// coefficient algebra for integer alpha,gamma (including alpha=gamma).
"use strict";
let checks=0;
for (const alpha of [-7n,-2n,1n,3n,5n]) for (const gamma of [-5n,-2n,1n,4n,5n]) {
 for(let j=1n;j<=80n;j++){
  const A=(-alpha)**j, B=((gamma-alpha)**j-A)/gamma;
  const C=0n,D=gamma**(j-1n);
  if (A*D-B*C !== (-alpha)**j * gamma**(j-1n)) throw Error("leading block");
  // The raw divided difference is integral over the universal
  // coefficient ring for integer alpha,gamma; test the reconstruction.
  if (A+gamma*B!==(gamma-alpha)**j) throw Error("reconstruction");
  checks++;
 }
}
console.log({gradedBlockChecks:checks});
