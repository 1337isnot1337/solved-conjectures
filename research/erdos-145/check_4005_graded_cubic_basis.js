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
// outside the fixed neighborhood. Then |D|~M: U0..U3=o(M) give B=-2D*f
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
