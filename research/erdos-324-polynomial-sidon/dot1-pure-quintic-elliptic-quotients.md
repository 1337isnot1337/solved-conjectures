# Three elliptic reductions for the fifth-power fixed-ratio route

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). For each fixed outer gap ratio of pure fifth powers, the genus-three collision curve has three explicit elliptic projections and its Jacobian splits up to rational isogeny. One projection gives an exact square-lifting test and makes the previous finiteness effective when the common gap scale has fixed prime support. Neither the support nor the width ratio is bounded in the conjecture.

For m>n coprime, let B be the common gap scale and X,Y be the doubled midpoints. Write x=X/(mB), y=Y/(nB), q=(m/n)^5, D=4(1−q)/5, A=(1−q)/5. The collision curve in the affine chart B≠0 is

    (y²+1)² − q(x²+1)² = D.

Indeed the normalized fifth-power gap polynomial is 5T⁴+10T²+1=5(T²+1)²−4. Positive ordered inputs require x>1, y>1 and m(x+1)<n(y−1).

## The three elliptic reductions

The three nontrivial projective sign involutions negate x, y, or the homogenizing coordinate. Their quotients are the even quartics V²=a t⁴+b t²+c with the rows below:

| Negated coordinate | t | V | a | b | c |
| --- | --- | --- | --- | --- | --- |
| x | y | q(x²+1) | q | 2q | q(1−D) |
| y | x | y²+1 | q | 2q | q+D |
| homogenizing coordinate | r=y/x | A/x²+r²−q | 1−A | −2q | q(q+A) |

For the last row, in the chart x≠0 set Z=1/x. The equation is A Z⁴+2(r²−q) Z²+r⁴−q=0 and completing the square gives the row. Each quotient has a nonconstant map to

    E: η² = ξ(ξ²+bξ+ac),     ξ=a t², η=a t V.

The three pairs ac and b²−4ac are nonzero for q>1, so each E is nonsingular and its quartic has genus one. The common quotient by the sign group is the conic in x²,y² and the square of the homogenizing coordinate. The three pulled-back spaces of differentials are distinct character spaces of the sign group: each is fixed by its involution, and no nonzero differential is fixed by the entire group because the conic has genus zero. They are independent and span the three-dimensional space. Thus the induced map from the product of the three elliptic Jacobians onto the collision Jacobian is an isogeny over Q, also after replacing those Jacobians by the displayed E models.

## Exact lifting and effective bounded support

For the second row a rational point (ξ,η) with ξ>0 lifts to a collision iff ξ/q=x² for rational x>1, and η/(q x)−1=y² for rational y>1 with m(x+1)<n(y−1). Take the displayed positive x and y, clear denominators in the midpoint reconstruction, and then remove the common gcd. The two square tests matter: rational points of E alone are not evidence of a fifth-power collision.

For a fixed finite set of primes supporting B, enlarge the set S by the primes dividing 2·5·mn. Then x and y are S-integers. The second row is an S-integral equation V²=q t⁴+2qt²+(q+D) with t=x; the polynomial is squarefree. The [effective bounds of Bérczes–Evertse–Győry](https://arxiv.org/abs/1301.7168) give a computable height bound on x and V from m,n,S, with no assumption about knowing an elliptic Mordell–Weil basis. Positive y is then determined, so this gives an effective finite enumeration and height bound for the primitive tuples in this slice. It does not bound the unrestricted rational denominators.

The companion exact arithmetic script checked the projection and Weierstrass identities at 2,871 constructed rational inputs and all three quotients. Those inputs use general rational q and are checks of the formulas, not fifth-power collisions.
