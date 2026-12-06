// Erdős dot 2, #145. Weighted leading-root shear without a norm penalty.
// Unreviewed algebraic lemma and a four-root application to a constant-D
// sextic component. This does not close a strip or settle a moment order.
//
// LEMMA. Let F(x,q) be a polynomial over Q with leading weighted part
// D (q-c*x^m)(q-c'*x^m), D!=0, c!=c', for weights (1,m), and with
// all other terms of weight < 2m. Let (x_i,q_i) be integer zeros,
// let z_i=q_i-c*x_i^m-Q(x_i), where deg Q<m, and let 0<=W<=L.
// Use columns x^w for w=0..L and x^(w-m*j) z^j for w=m..W,
// j=floor(w/m). For any square evaluation determinant H in this full
// support (one row per column), the exact identity is
// H=(c'-c)^(sum(j-1)) H0,
// where H0 evaluates the integer columns x^w and x^(w-m)q.
// Consequently H=0 if |H/(c'-c)^(sum(j-1))|<1. No height or conjugate
// ordinate loss is incurred beyond the explicit branch-gap factor.
//
// PROOF. The relation reduces q-degree to <=1 without increasing
// weight. In each weight w>=m the graded space has basis x^w and
// x^(w-m)q: the monic quadratic in q is a division basis. On the two
// graded branches q=c*x^m and q=c'*x^m the w-th vertical column has
// values 0 and (c'-c)^j*x^w, respectively. Thus its leading normal
// form is (c'-c)^(j-1)*(x^(w-m)q-c*x^w), with terms only in lower
// weights. Those lower terms are included, since W<=L and all vertical
// levels up to W are present. The block-triangular determinant change
// proves the identity, and the integer columns imply the lower bound.
// The shifted support is itself linearly independent modulo F, via the
// same block-triangular change, so a vanishing determinant on too many
// points produces a genuine auxiliary relation and can use Bezout.
// l>=W can be chosen freely: the horizontal fraction A lies in [.5,1].
// Equivalently take (z/(c'-c))^j instead; the determinant then differs
// from the integer one by a factor 1/(c'-c) per vertical column only.
// A uniform bound |c'-c|=X^O(1) costs O(N) in log_X of the determinant.
//
// FOUR-ROOT APPLICATION (constant D, degree six). Normalize the horizontal
// coordinate w=(d-d_*)/d_*, f=(1+w)^(-2), cofactor Q0~X^b. In the scaled
// quadratic A+B y+D y^2, let U=B+2Df, W=A+Bf+Df^2, M=max(||B||,|D|).
// Use proximity exponents s>=u>=w0>=a for four roots, with the other roots
// outside the fixed neighborhood. Assume a>delta>0. Then |D|~M: U0..U3=o(M) give B=-2D*f
// through degree three up to o(M). If w0-a>delta, |U3|~M X^(-a)
// from the unique slowest root; and |U2|<<M X^(-(w0+a)),
// |U1|<<M X^(-(u+w0+a)), |U0|<<M X^(-sum exponents).
// At a center with |W6|<<M X^(-q6), write lambda=min(w0-a,q6-2a)>delta.
// The leading-coefficient equation shifted by f3=-4 is
// D eps^2+U3 eps+W6-5U2+6U1-7U0=0.
// The constant term is O(M X^(-2a-lambda)); one root is
// O(X^(-a-lambda)), the other has size asymptotic to |U3/D|.
// In raw cubic coefficients this yields |c'-c|~X^(1-5p-a) and
// |c - Q0*f3/d_*^3|<<X^(1-5p-a-lambda). Pick this branch c.
// After rounding the lower quadratic reciprocal terms to integer Q,
// the ordinate divided by c'-c on a viable contour of exponent t has
// bound exponent
// J(t,d)=5p-1+a+max(2(p-t), b-4t, b-3t-a-lambda, b-d, 0),
// where d is the sum of the clipped proximity exponents. The terms
// bound lower rounding, the reciprocal tail, the leading coefficient
// error, and the small analytic branch correction, respectively.
// The pole-rank formula of the mixed support proof then applies with
// denominator 3 rather than 4 and with only the vertical columns
// eligible to carry poles. The support fraction A must be >=1/2;
// taking A<1/2 would omit some pure columns needed by the exact change.
// This option does not apply if the leading root is repeated (quintic)
// or if U3 dominance and the two real-root estimates have not been shown.
//

// QUINTIC VARIANT (constant D and discriminant degree exactly five).
// Now c=c'=-B3/(2D) is rational and known. Let Z=q-c*x^3-Q(x), deg Q<=2.
// For weights (2,5) on (x,Z) the graded equation is Z^2-Gamma*x^5,
// Gamma=Delta5/(4D^2)!=0. Include pure x^n for 0<=n<=L and, for each
// odd weight w=5,7,...,2I+5, include x^i Z^j with j the largest odd
// integer <=w/5 and i=(w-5j)/2 (so i<=4). Require L>=I+3.
// Graded reduction sends this vertical column to Gamma^((j-1)/2)
// times x^((w-5)/2) Z, plus terms of smaller weighted degree.
// These smaller terms are all supplied. Finally replace these Z-linear
// columns by q-linear columns using the included pure terms through
// x^(I+3). Thus the evaluation determinant of the Z-support differs
// from the integer determinant by exactly Gamma^(sum (j-1)/2).
// Dividing Z by either square root of Gamma changes this to a factor
// Gamma^(-1/2) per vertical column, costing O(N) exponents. The
// leading normalized ordinate penalty is J0*C^2/(5/2), since the
// odd j have asymptotic density 2/5 per vertical index. The fraction
// restriction is again A>=1/2.
//
// For four roots, suppose a>delta, u-w0>delta, q6>w0+a+delta and
// q5>3*(w0+a)/2+delta. Here qj bounds |Wj|/M by X^(-qj).
// The unique slowest pair gives U2~M X^(-B*) in magnitude, B*=w0+a.
// U4=10D~M. From Delta6=0 we get U3^2=-2U2U4+o(M^2 X^(-B*)),
// as U1,U0,W6 are of strictly smaller size. Thus |U3|~M X^(-B*/2).
// In Delta5=2U2U3+2U1U4+2U0U5-4D W5 the first term dominates,
// since u>B*/2+delta. In raw coordinates, |Gamma|~X^(2-9p-3B*/2).
// The cubic coefficient difference is exactly -U3/(2D) in normalized
// units. Therefore the divided ordinate can be bounded on contours by
// J(t,d)=9p/2-1+3B*/4+max(2(p-t),b-4t,b-3t-B*/2,b-d,0).
// This is a genuinely different contour cost for the quintic branch;
// it does not require a discriminant-leading separation or denominator.

// Complementary families. In the distinct-leading-root case one may
// replace BOTH weight-w basis columns by the normalized powers of
// q-c*x^m-Q(x) and q-c'*x^m-Q(x), divided by (c'-c)^j. Their leading
// branch evaluations are (0,1) and ((-1)^j,0) after removing x^w.
// Hence each block determinant differs from the integer basis by
// 1/(c'-c) up to sign, regardless of j. In the quintic case one may
// likewise use a single normalized column at every even AND odd
// weight through 2L, taking the largest j of matching parity. The
// lower-weight reduction includes all pure reference columns even
// when the original support chose their vertical power representatives.
// This gives power-column densities 1/(2m) and 1/5, respectively.
// Near the first padded-envelope quintic box the new modes have negative
// numerical saving; the actual-p replay closes that band separately.
// These bases are alternative analytic tools, not needed for that replay.
//
// Finite checks below verify the graded-multiplier identity in quadratic
// rings Q(sqrt N) for multiple N and powers. The proof is not numerical.
"use strict";
for (const N of [-7n,-2n,2n,3n,5n,13n]) {
 const add=([a,b],[c,d])=>[a+c,b+d];
 const mul=([a,b],[c,d])=>[a*c+N*b*d,a*d+b*c];
 const neg=([a,b])=>[-a,-b];
 const scale=([a,b],s)=>[s*a,s*b];
 const eq=([a,b],[c,d])=>a===c&&b===d;
 const c=[3n,1n], cp=[3n,-1n],gap=add(cp,neg(c)),S=add(c,cp),P=mul(c,cp);
 let A=[1n,0n],B=[0n,0n],power=[1n,0n];
 for(let j=1;j<=100;j++){
   // Multiplication by q-c modulo q^2-(c+c')q+cc'.
   [A,B]=[neg(add(mul(c,A),mul(P,B))),add(A,mul(cp,B))];
   if(!(eq(A,neg(mul(c,power)))&&eq(B,power)))throw Error(String(N)+":"+j);
   power=mul(power,gap);
 }
}
console.log({gradedIdentities:600});
