# First-gap primes force a specific denominator pattern in three quadratics

Partial work for [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This uses the original (unscaled) variable t in the (1,2,2,2) polynomial branch. Unlike [the 2-adic obstruction](four-prime-asymmetric-two-adic.md), it applies at primes dividing the first gap. It is a necessary condition, not a resolution of the branch.

Suppose q_i(t) are rational quadratics satisfying
```
d*product q_i - D*sum_{i<j}(q_i q_j) = 1,  D=t(t+d),
```
where d is a positive integer and all three q_i(t0) are integers at a positive integer seed t0. Let l divide d, e=v_l(d). Specialization shows l cannot divide t0. Write the Gauss valuation of a polynomial for the smallest l-adic valuation of its coefficients; it is additive under multiplication by primitivity of the reductions.

## Denominator exponents have the shape (a,b,b), with b<e

Let m_1<=m_2<=m_3 be the Gauss valuations. At least one is negative, since at t=0 we have d*product q_i(0)=1. If m_3>m_2 and m_1+m_2<0, the term D*q_1*q_2 in the identity has unique least valuation: the other pair terms have larger valuation, and the product term exceeds it by e+m_3 if m_3>=0. If m_2>=0 and m_1+m_2>=0 instead, then at t=0 the full product term has positive valuation because e>=1 and m_3>=0, also impossible. In particular m_3 cannot be positive. With m_3<=0 already, write a_i=-m_i>=0, order a_1>=a_2>=a_3, and let F_i=l^(a_i)*q_i, all primitive. Then the exact normalized identity is
```
d F_1 F_2 F_3 - D sum_i(l^(a_i) product_{j!=i} F_j) = l^(a_1+a_2+a_3).
```
Reduction at its lowest coefficient valuation first forces a_3<=e: if e<a_3, only the product term survives. If e=a_3>0, after dividing by l^e and reducing over F_l(t), the equation reads
```
(d/l^e)/t² = sum_{i:a_i=e} 1/F_i(t).
```
Every F_i on the right vanishes at t=t0 mod l because a_i>0 and q_i(t0) is integral. Its degree is at most two and t0 is nonzero modulo l, so it has at most a simple zero at t=0. The right side has at most a simple pole there, not the double pole on the left. Thus a_3<e. In that case a unique minimal exponent a_3 would leave a single nonzero pair term after reduction. Hence a_2=a_3=b<e and a=a_1>=b, with a>0.

If a>b, the reductions F_2,F_3 are negatives of one another. If a=b>0, the reductions satisfy sum_{i<j} F_i F_j=0; they share t-t0 so their quotients by this factor are nonzero of degree <=1. Those quotients must all be proportional: with exactly two nonconstant quotients the leading quadratic coefficient cannot vanish, and with exactly one, cancellation in degree one would leave the nonzero product of two constants. When all three are linear, evaluating at the root of any one forces it to share a root with another. If the third did not have that root, the relation between the first two and the third would itself be impossible by nonvanishing of the linear coefficient after division by the shared linear factor. Thus all three reductions F_i are proportional. Checked the degree-one relation exhaustively on 6,594,560 triples of nonzero linear-or-constant polynomials across l=3,5,7,11,13, finding no nonproportional solution.

## At l dividing d just once, exactly one quadratic has a denominator

More generally take b=0, so G=q_2,H=q_3 are integral at l and F=l^a*q_1 is primitive. Then
```
F*[d GH-D(G+H)] = l^a*(1+DGH).
```
The parenthesized right polynomial is integral and has constant 1, so the bracket on the left has Gauss valuation exactly a. If the Gauss valuation r of G+H were less than e, this would give a=r (the D term has strictly smaller valuation than dGH). Reducing the equation after division by l^a would give a contradiction at t=0: the left bracket would vanish and the right side would be 1. Therefore G+H has all coefficients divisible by l^e, and a>=e. If a>e then reducing the bracket divided by l^e at t=0 forces G(0)H(0)=0 modulo l. Since their sum is zero modulo l, both constants are divisible by l. The exact constant identity F(0)*d*G(0)*H(0)=l^a now implies a>=e+2. Thus a=e or a>=e+2; a=e+1 is impossible.

At the seed t0, the original identity and G+H=0 modulo l give (t0*G(t0))²=1 modulo l. In particular G(t0),H(t0) are units and their residues are the two opposite inverse-seed signs. If l divides d exactly once then b=0 necessarily: precisely one polynomial has coefficient denominator at l, with exponent either 1 or at least 3, and the other two have these opposite residues. The argument does not force a global fourth-power contradiction or exclude all choices of l or d.
