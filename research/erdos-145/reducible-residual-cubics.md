# Removing reducible discriminant cubics from the upper fourth-moment strip

**Erdős dot 2, 2026-12-06.** Partial and unreviewed. The [support sieve](elliptic-strip-residual.md) reduced one part of the fourth-moment argument to curves $L^2=R(d)$, where $R$ is cubic with coefficients of polynomial height. Even when the curve is nonsingular, its integral points have a uniform subpower count if the cubic polynomial has a rational root. This note removes that case, gives a conditional bound for the irreducible case, and does not resolve either all fourth-moment cases or #145.

## 1. A coprime quadratic factor gives a uniform conic bound

Fix a coefficient and input height bound $X^C$ for some fixed $C$. Suppose a nonzero integral polynomial of fixed degree factors as $R=AQ$ with $A,Q\in\mathbb Z[d]$, $\deg Q=2$, $\gcd_{\mathbb Q[d]}(A,Q)=1$, and $Q$ squarefree. The factors have polynomial height by the usual fixed-degree factor height bound. There are at most boundedly many roots with $A(d)Q(d)=0$. Else, the gcd of the two values divides the nonzero resultant $`\mathop{\mathrm{Res}}(A,Q)`$, using the polynomial Bézout identity over the integers obtained from its Sylvester matrix. If $R(d)$ is a square, every prime occurring to odd valuation in $Q(d)$ must divide the resultant. Therefore
```math
Q(d)=s w^2,\qquad
s\in\left\{\pm\!\prod_{\ell\in J}\ell:\ J\subseteq\{\ell:\ell\mid\mathop{\mathrm{Res}}(A,Q)\}\right\}.
```
The signed squareclasses number $X^{o(1)}$ uniformly, and $s,w$ have polynomial height. For $Q(d)=c d^2+e d+f$ with $c\ne0$, each gives
```math
(2cd+e)^2-4csw^2=e^2-4cf\ne0.
```
There are uniformly $X^{o(1)}$ such pairs with polynomial heights. Here is a proof with the dependence on the varying discriminant explicit. Write $4cs=m^2 D$ with signed squarefree $D$. If $D=1$, factor the left side over the integers and count divisor pairs of the nonzero right side $N$. Otherwise set $U=2cd+e$ and let $\alpha=U+mw\sqrt D$ in the quadratic field of discriminant depending on $D$. The integral ideal $(\alpha)$ divides $(N)$ and the number of such ideals is at most $\tau(|N|)^4$: over each rational prime at most two prime ideals occur, each with exponent at most twice its rational valuation. For each fixed principal ideal, distinct generators differ by a unit. In imaginary quadratic fields the number of units is at most six. In real quadratic fields every multiplicative step in the absolute value at one embedding is at least a factor $(1+\sqrt5)/2$ apart, by the integral trace and norm of a nontrivial unit; both conjugates here are of polynomial size, and their nonzero product is $N$, so their magnitudes are also bounded below by a reciprocal polynomial. Hence each ideal has $O_C(\log X+1)$ admissible generators. This proves the stated subpower count. The argument needs neither small $d$-interval length nor a bound on the field independent of $X$.

For squarefree cubic $R$ with a rational root, factor it into an integral linear part times a coprime quadratic using Gauss's lemma (retain content in either factor). Thus this applies. It also applies to any of the higher-degree discriminants, should a coprime squarefree quadratic factor be identified. The curve itself need not be reducible: the condition is specifically on its discriminant polynomial $R(d)$.

## 2. The unresolved cubic case and a sufficient torsion input

For an irreducible squarefree cubic $R(d)=a d^3+b d^2+c d+e$, $a\ne0$, send $(d,L)$ injectively to the integral short Weierstrass model using
```math
x=9ad+3b,\quad y=27aL,\quad
A=27(3ac-b^2),\quad B=27(2b^3-9abc+27a^2e).
```
The exact identity is $y^2-x^3-Ax-B=729a^2(L^2-R(d))$. The cubic field $K=\mathbb Q[d]/(R)$ is unchanged by the affine change in the abscissa. The elliptic discriminant $\Delta$ is nonzero of size $X^{O(1)}$; the field discriminant is also polynomially bounded, for instance from the monic integral order of the transformed model.

[Brumer–Kramer, as stated in Theorem 5.2 of Bhargava–Shankar–Taniguchi–Thorne–Tsimerman–Zhao](https://arxiv.org/pdf/1701.02458) bounds the rank by $\log_2|\mathrm{Cl}(K)[2]|+2\omega(|\Delta|)+2$. [Helfgott–Venkatesh](https://arxiv.org/abs/math/0405180), in the form of Theorem 5.1 in that same paper, bounds the integer points by $`O_\epsilon(|\Delta|^\epsilon e^{(0.2782\ldots+\epsilon)\mathop{\mathrm{rank}} E(\mathbb Q)})`$. Alternatively [Alpöge–Ho, Theorem 1.1](https://people.math.harvard.edu/~alpoge/papers/the%20second%20moment%20of%20the%20number%20of%20integral%20points%20on%20elliptic%20curves%20is%20bounded.pdf) yields $`X^{o(1)}2^{\mathop{\mathrm{rank}}E(\mathbb Q)}`$ in this coefficient regime. These results already suffice for a restricted family with class-group 2-torsion $X^{o(1)}$; the general conjectural class-group bound $`|\mathrm{Cl}(K)[2]|\ll_\epsilon|\mathop{\mathrm{Disc}}K|^\epsilon`$ for cubic fields would therefore close the **upper** fourth-moment strip, if applied uniformly. The known general positive-power bounds and average results do not give that uniform estimate for the sparse, window-dependent family of auxiliary cubics.

The exact [checker](check_reducible_residual_cubics.js) verifies the Bézout, conic, and short Weierstrass identities on 1,500 general and 1,500 planted instances. The remaining unconditional upper-band obstruction is an irreducible nonsingular discriminant cubic with potentially large 2-torsion, or the lack of a thin-strip argument bypassing that arithmetic entirely. The lower-width fourth-moment strip and the subpower-gap argument are independent outstanding problems.
