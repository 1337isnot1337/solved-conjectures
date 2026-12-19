// Erdős dot 2, #145. Unreviewed auxiliary reduction beyond moment four.
// Arithmetic check for the low-prime-witness replacement of Chan (12).
// Source: Chan, https://arxiv.org/pdf/2310.08448, Lemma 1, (7), (12), Proposition 2.
// This does not address the larger Case 2 band or prove a higher moment.
//
// Fix 4 <= gamma < 55/13. Put
//   s=(gamma-1)/3+(110-26*gamma)/138,
//   A=28-19*s, B=gamma-1+4*s.
// Then 3s>gamma-1, A>B>0, 1<=s<14/13. Choose any h_c in (1/A,1/B).
// Large P>=H^s: (12) is O(X/[H^(gamma-3) log^6 H]) because
// H^(3s-gamma+1) eventually beats log^3 H and log P >= log H.
// For low P<=H^s, separate gaps that admit this prime bin as a witness.
// A witness is an interval inside a gap containing >=c H/log H distinct
// positions divisible by prime squares with primes in [P,2P), where
// P>=H log H/4 and c>0 is fixed (for instance c=1/(64*gamma)).
//
// Small h=log_X H<=h_c: each witnessed gap furnishes
// >> (H/log H)^4 distinct ordered quadruples of such positions.
// Choose one prime per position; the four primes are distinct since P^2>H.
// Different squarefree gaps have disjoint interiors, so no tuple of
// positions is charged to two gaps in this bin. For any four primes and
// three differences (O(H^3) choices), the first position lies in one residue
// class modulo their squared product (CRT). It has O(X/P^8+1) choices.
// The prime quadruples cost O((P/log P)^4); hence the number of witnessed
// gaps times H^gamma is
//   O(H^(gamma-1) * (X/P^4 + P^4) * (log H/log P)^4).
// The first term is O(X H^(gamma-5)/log^4 H), since P>=H log H/4;
// the second is O(X^(h_c*B)). Both terms sum to o(X) over the relevant
// dyadic H>=H0(X)->infinity and O(log H) dyadic low prime bins per H.
// Choose the witness interval length at most H; allowing a fixed constant
// multiple of H changes no estimate. Endpoints can be restricted to [X/2,X]
// and the argument only uses first positions in an interval of length O(X).
//
// For h>=h_c at low P, use Chan Proposition 2 with derivative order r=7,
// applied to n/u^2 with lambda_7 ~ X/P^9, strip tolerance H/P^2.
// The three terms are X^(1/28) P^(19/28), H^(1/15) P^(13/15),
// H^(1/6)P/X^(1/6), plus 1. Their ratios to H have a fixed power
// saving since h_c*A>1, s<14/13, h<=.201. So there are no witnesses here.
// To apply this inside Huxley's argument, first count/discard the gaps with
// a low-prime-bin witness directly, then use the usual high-bin (7) witness
// on the remainder. No stronger version of (12) at low P is implied.
// This eliminates the Case 3 comparison barrier for every fixed gamma in
// [4,55/13); it does not handle other strip estimates above four.

"use strict";
const n=1000000n;
let count=0;
function verify(g,m){
 const d=138n*m;
 const s=46n*(g-m)+110n*m-26n*g;
 const A=28n*d-19n*s, B=138n*(g-m)+4n*s;
 if(!(s>=d && 13n*s<14n*d && 3n*s>138n*(g-m) &&
      A>B && B>0n && 14n*d>13n*s &&
      201n*(6n*s-5n*d)<1000n*d))throw Error(String(g));
 const hNum=(A+B)*d,hDen=2n*A*B;
 if(!(hNum*A>d*hDen && hNum*B<d*hDen &&
      1000n*hNum<201n*hDen && hNum>0n))throw Error("switch");
}
for(let g=4n*n;13n*g<55n*n;g++){verify(g,n);count++;}
verify(55n*n-1n,13n*n);
// All displayed inequalities except the choice of h_c are affine in gamma.
// At gamma=55/13 the two strict gaps become equalities, and s=14/13.
// h_c=(A+B)d/(2AB) is strictly between d/A and d/B for every valid gamma.
// The finite loop is a replay check, not a discretization assumption.
console.log({exactRationalCheckpoints:count+1,exclusiveUpper:"55/13"});