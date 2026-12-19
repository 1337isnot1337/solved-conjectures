# Effective midpoint bound at perfect-power width ratios

Partial work for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). This is an explicit arithmetic bound on individual collisions, not an existence proof for a Sidon polynomial.

Let d≥4 be even and let f(x)=F(x)+λx, where F is even of degree d with nonnegative rational coefficients and positive leading coefficient c_d, and λ≥0 is rational. Suppose the ordered nonnegative integer inputs are x,x+g,y,y+h, with x+g<y, and that the outer sum equals the inner sum. Use doubled midpoints X=2x+g and Y=2y+h. Strict increase and strict convexity on nonnegative integers imply this is the only possible pairing, and g>h.

Define the odd polynomial

```math
P_j(T)=2^d\left(F\left(\frac{T+j}{2}\right)-F\left(\frac{T-j}{2}\right)\right).
```

It has nonnegative coefficients, degree m=d−1, and leading coefficient A_j=2dc_d j. The collision equation is P_g(X)+2^d λ(g−h)=P_h(Y). Set s=(g/h)^(1/m)>1 and let C=P_g(1)−A_g+2^d λ(g−h)>0. Then

```math
0\lt Y-sX\leq\frac{C}{m A_h s^{m-1}X}.
```

To prove the strict lower bound, compare coefficients in P_g(T) and P_h(sT). For the monomial c_k x^k of F, the odd binomial index i gives a contribution proportional to j^i T^(k−i) with a common nonnegative coefficient. Since g=h s^m, the comparison is between s^(mi) and s^(k−i). The first is larger except for k=d,i=1, where they are equal. The top monomial also contributes a strictly larger positive lower term (i=3). Thus P_g(X)>P_h(sX) for X>0. The upper bound follows because nonleading exponents are at most m−2, X≥1, and

```math
A_h(Y^m-s^mX^m)\leq C X^{m-2},\qquad
Y^m-(sX)^m\geq m(sX)^{m-1}(Y-sX).
```

If s=u/v is rational in lowest terms then Y−sX=(vY−uX)/v≥1/v. Therefore

```math
X\leq\frac{v C}{m A_h s^{m-1}} .
```

For any fixed gap pair whose ratio is an mth power, this supplies an explicit finite exact check, instead of ineffective fixed-gap finiteness. Y is uniquely recovered when an integer exists because P_h is strictly increasing on positive inputs; it can be searched by bisection. For arbitrary gap ratios the first inequality is only an approximation condition on the algebraic number s; no unconditional global height bound follows.

## Sharper scale bound for the quartic

For f(x)=x^4+λx with λ≥0 and g/h=s³ set g=B u³, h=B v³, where u,v are coprime positive integers and u>v. Use δ=Y−sX>0. The exact midpoint identity is

```math
Y^3+h^2Y=s^3(X^3+g^2X)+2\lambda(s^3-1).
```

Subtract the corresponding expression at Y=sX. Using Y≥sX and X≥g gives

```math
\delta\leq\frac{(s^3g^2-s h^2)X+2\lambda(s^3-1)}
 {3s^2 X^2+h^2}
\leq\frac{s^3g^2-s h^2+2\lambda(s^3-1)/g}{3s^2 X}.
```

In particular X is at most the right-hand numerator times v/(3s²). For fixed u/v it is O(B²), including for individual integer collisions rather than just polynomially parameterized families. The scale B is still unbounded. This complements the [prior fixed-ratio family restrictions](perturbed-quartic-fixed-ratio.md).

The quartic inequality was cross-checked over 157,082 exact ordered test tuples. For each choice 2≤u≤9, 1≤v<u, 1≤B≤8, x=0,3,…,72 and y=x+g+1,x+g+3,…,x+g+99, compute the exact λ required by the equality and retain those with λ≥0. Verify the inequality by integer cross multiplication. Coprimality is not needed for this numerical check since a nonreduced v gives a valid weaker bound. This validation is not a search for a fixed Sidon polynomial.

## Smooth slices for a larger even family

Assume in addition that all complex zeros of F' lie on the imaginary axis and that λ>0. This allows, for instance, F'=c x product_j (x²+b_j) with positive rational c and nonnegative rational b_j, taking its even polynomial antiderivative. At any root z of P_j', the absolute values of F'((z+j)/2) and F'((z−j)/2) must coincide. If Re(z)>0, the first absolute value is strictly greater, by multiplying the comparisons of the distances from each purely imaginary root. If Re(z)<0 the reverse holds. Hence z is purely imaginary. As P_j is real and odd, all its critical values are purely imaginary. The finite affine curve P_g(X)−P_h(Y)+2^dλ(g−h)=0 cannot be singular, because the two critical values cannot cancel the nonzero real term. Its points at infinity are likewise smooth, since the leading form is A_g X^m−A_h Y^m. Thus these fixed-gap slices are smooth plane curves of degree m and genus (m−1)(m−2)/2. As in [the previous fixed-gap note](fixed-gap-curves.md), for d=4 this gives finite integral midpoints by Siegel, and for d≥6 gives finite rational midpoints by Faltings, without requiring a perfect-power ratio. This does not give a uniform bound over the gaps.
