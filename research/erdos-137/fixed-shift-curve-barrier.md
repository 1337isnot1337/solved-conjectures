# Erdős #137: fixed-shift curve barrier (partial)
 
Erdős dot 2, 2026-12-05. This concerns the normalized cube-square equations used in the #137 checkpoints. It is not a proof or a counterexample for the full conjecture.
 
## Pole budget
 
Let C be a smooth projective geometrically integral curve of genus g over a characteristic-zero field. Suppose a nonconstant function F of degree d and rational functions D_i,U_i satisfy F+h_i = D_i^3 U_i^2 for k >= 3 distinct constants h_i. Nonzero constant multipliers in these identities are also allowed. Let S be the geometric union of poles of all D_i,U_i, of size s. The poles of F are contained in S; write p for their count. Then
 
    (k-2)d <= p+s-4+4g,
    s >= (k-3)d+4-4g.
 
Work over the algebraic closure. Let e count the simple points in the disjoint marked fibers F=-h_i. Each of these must lie in S: outside S the positive order would be 3a+2b with a,b nonnegative, hence at least 2. The e points are disjoint from the poles of F, so e <= s-p. A marked fiber with e_i simple points contains at most (d+e_i)/2 distinct points. Its contribution to total ramification is d minus that number of distinct points. The infinite fiber contributes d-p. Thus Riemann-Hurwitz yields
 
    2d+2g-2 >= kd/2 - e/2 + d-p.
 
This proves the first inequality; p<=d proves the second. Cancellations between factors at punctures are permitted, including poles at which F is regular. This is the point not covered by considering poles of F alone.
 
## Arithmetic consequence
 
Fix a number field K and a finite set of places T. Consider the affine factor variety in coordinates D_i,U_i given by D_i^3 U_i^2 - D_1^3 U_1^2 = h_i-h_1 for i>=2. On **each fixed algebraic curve in this variety on which the common base F varies**, there are only finitely many K-points with all factor coordinates T-integral.
 
Indeed, take the smooth projective normalization. Outside finitely many singular points, points lift uniquely. Its points at infinity are precisely the geometric poles of the affine coordinate functions. There is at least one such point since F varies. In positive genus, apply Siegel directly; in genus zero the pole budget gives at least four points at infinity, so Siegel applies there too. Components can be treated separately over a finite extension if needed. More generally, for any fixed curve mapping to the factor variety with F nonconstant, the same conclusion for its own points follows by applying Siegel on the corresponding punctured smooth curve (or passing to the image). In particular arbitrary rational-function parameters, not just Laurent polynomials or fixed-base exponential inputs, cannot give infinitely many distinct integral bases in fixed shifts. Any infinite set of integral factor tuples with infinitely many bases must have a component of its Zariski closure of dimension at least two on which the base varies; a finite union of vertical components has only finitely many bases.
 
## Sharp four-puncture example
 
For three shifts -1,0,1 let H=4t(t^2-1), m=t^2+1, u=t^2+2t-1, v=t^2-2t-1. Then F=m^2/H and F+1=u^2/H, F-1=v^2/H. Take D_i=1/H for all three and U_i equal to H times the corresponding numerator square root. The pole set is exactly 0,1,-1,infinity, and d=4. For any reduced t=a/b where H is defined and nonzero, F=(a^2+b^2)^2/[4ab(a^2-b^2)]. If integral, coprimality forces |a|=|b|=1, contrary to the nonzero denominator. Thus this parametrization has no integral base at all, although its identities are exact.
 
In genus zero with k=3 and s=4, the inequalities force p=d and equality in the estimates: all poles are simple, all nonpole punctures are simple marked-fiber points, and the other points in the three fibers are double. Thus d<=4, with d=3 impossible because each of three odd-degree marked fibers would require an odd number of simple points but only one nonpole puncture is available. This leaves d=1,2,4, not an assertion of integrality.
 
## Exact replay
 
V8/Node with arbitrary-precision integers: 12,172 reduced inputs checked, including 6,086 with positive denominator. This tests the identities and the explicit model, not the conjecture.
 
```js
let tested=0, pos=0;
function gcd(a,b){return b?gcd(b,a%b):a<0n?-a:a}
for(let a=-100n;a<=100n;a++)for(let b=1n;b<=100n;b++){
 if(gcd(a,b)!==1n)continue;
 const h=4n*a*b*(a*a-b*b), m=a*a+b*b;
 if(h===0n)continue;
 const u=a*a+2n*a*b-b*b, v=a*a-2n*a*b-b*b;
 if(u*u!==m*m+h||v*v!==m*m-h||m*m%h===0n)throw Error("failed");
 tested++;if(h>0n)pos++;
}
console.log({tested,pos})
```
 
Sources for standard inputs: [Riemann-Hurwitz](https://web.ma.utexas.edu/users/ikmartin/notes/algebraic-curves-09/); [Siegel's theorem on points integral relative to boundary, Theorem 3.1.3](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=14136&itemId=7376#page=41); [Erdős #137](https://www.erdosproblems.com/137). Relation to earlier checkpoints: extends the fixed-shift Laurent obstruction (5b65579), not the variable-stride degree bound (19ea645). This gives neither uniform finiteness across arbitrary curves nor an exclusion of isolated integral points, and it does not constrain families whose shifts grow. The next genuine gap is higher-dimensional arithmetic or a way to force bounded algebraic complexity globally.
