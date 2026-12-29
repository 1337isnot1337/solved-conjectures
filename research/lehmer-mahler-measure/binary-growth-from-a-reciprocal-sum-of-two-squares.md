# Binary growth from a reciprocal sum of two squares

Let $`p`$ be a sufficiently large odd prime, $`n=\lceil\log_2p\rceil`$ and $`x\in\mathbb F_p^\times`$ have order greater than $`\sqrt p`$. Write $`u_n(x)`$ for the collision probability of two independent fair binary sums on $`1,x,\ldots,x^{n-1}`$. For every fixed $`C>0`$ there is $`c_C>0`$ such that, for any $`1\le a,b\le Cn`$,
```math
 \begin{gathered}
 (x^a-x^{-a})^2+2(x^b-x^{-b})^2=0
 \\\Longrightarrow\qquad u_n(x)\le e^{-c_C n},
 \qquad |\{\text{binary sums at }x\}|\ge e^{c_C n}.
 \end{gathered}                                                       \tag{1}
```
The two exponents can vary with the prime. The relation is invariant under inversion, so it holds at $`x^{-1}`$ whenever it holds at $`x`$. Its nonzero solutions encode a square root of $`-2`$ in a rational function that is itself invariant under inversion.

At any multiplicative order, take $`A,B\in\mathbb Z[T,T^{-1}]`$ with $`A(T)/B(T)=A(T^{-1})/B(T^{-1})`$ as rational functions. Let $`D`$ be any positive integer and suppose $`B(x)\ne0`$ and $`A(x)^2+D B(x)^2=0`$. Clear the lowest Laurent monomial from $`A^2+D B^2`$ to obtain an integer polynomial $`G`$. Write $`s=\deg G`$, $`W=\max(2,\|G\|_1)`$ and $`h=-n^{-1}\ln u_n(x)`$. With an absolute implied constant,
```math
 h\gg\min\left\{1,\frac{n}{1+s},
                \frac{\ln(2+\ln W)}{\ln(2W)}\right\}.                   \tag{2}
```
In (1) the cleared degree is at most $`4\max(a,b)`$ and the sum of absolute coefficients is at most $`12`$. The order assumption ensures $`x^{2b}\ne1`$ for all sufficiently large $`p`$. At smaller orders the same conclusion holds whenever $`x^{2b}\ne1`$. The support bound follows from Cauchy–Schwarz.

## A native obstruction in the trace field

If $`\alpha`$ is an algebraic unit and $`\mathbb Q(\alpha+\alpha^{-1})`$ contains an imaginary quadratic field $`K`$, then its ordinary Mahler measure satisfies
```math
                  M(\alpha)\ge
                  \left(\frac{1+\sqrt{17}}4\right)^2.                   \tag{3}
```
Let $`f`$ be the monic minimal polynomial of $`\alpha`$ over $`K`$, of degree $`d`$ and unit constant coefficient $`v`$. Since $`K`$ is imaginary quadratic, $`|v|=1`$. Set $`f^\dagger(z)=z^d\overline{f(1/\bar z)}`$. These two polynomials have no common root. Otherwise irreducibility gives $`f^\dagger`$ proportional to $`f`$, so some automorphism fixing $`K`$ sends $`\alpha`$ to $`1/\bar\alpha`$. Composing with ordinary complex conjugation gives an automorphism inverting $`\alpha`$ and conjugating $`K`$. Inversion fixes $`\alpha+\alpha^{-1}`$, hence fixes $`K`$ pointwise, a contradiction.

The rational function $`v f^\dagger/f`$ has modulus one on the unit circle and value one at zero. It is a quotient $`B_1/B_2`$ of finite Blaschke products, normalized by a common phase so that $`B_1(0)=B_2(0)=t=1/M(f)`$. Indeed the interior poles are the roots of $`f`$ inside the disk and the interior zeros are the reflected exterior roots. The product of moduli of either list is $`1/M(f)`$ because $`f`$ is monic with $`|v|=1`$. Removing their Blaschke factors leaves a constant of modulus one. Coprimality implies that the ratio is nonconstant and that no boundary root occurs.

Let $`c_m`$ be its first nonconstant Taylor coefficient. The unit $`f(0)`$ makes all these coefficients algebraic integers in $`K`$, hence $`|c_m|\ge1`$ by the imaginary quadratic norm. For any analytic $`b(z)=\sum b_jz^j`$ bounded by one on the disk, $`|b_m|\le1-|b_0|^2`$ for $`m\ge1`$. Average $`b`$ over the rotations by $`m`$th roots of unity and apply Schwarz–Pick at zero to the resulting function of $`z^m`$. Comparing coefficients of $`B_1=(v f^\dagger/f)B_2`$ at degree $`m`$ gives $`t\le t|c_m|\le 2(1-t^2)`$. Thus $`M(f)\ge(1+\sqrt{17})/4`$. Since $`K\subseteq\mathbb Q(\alpha)`$, the rational minimal polynomial is $`f\bar f`$ and $`M(\alpha)=M(f)^2`$. This proves (3). Schinzel’s theorem gives the more general conjugate-reciprocity bound over totally real and CM coefficient fields. [Schinzel, Chapter 6, Theorem 72](https://www.cambridge.org/core/books/abs/polynomials-with-special-regard-to-reducibility/polynomials-over-a-kroneckerian-field/05198395486899EAAFAF13AABC5933AF)

## Transferring the obstruction to the given multiplier

When $`h`$ is sufficiently small, the original-width inverse theorem gives a marked algebraic unit $`\alpha`$ with $`H=\ln M(\alpha)\ll h`$ and degree $`d_\alpha\ll nh/\ln(2+1/h)`$. At arbitrary order this source may be cyclotomic. The degree and measure estimates still hold. Indeed the negative logarithm of the largest endpoint atom is at most $`-\ln u_n(x)`$. Marking gives an evaluation map $`\mathbb Z[\alpha,\alpha^{-1}]\to\mathbb F_p`$ sending $`\alpha`$ to $`x`$. [Original-width inverse theorem and norm test, (3)–(4)](binary-growth-from-the-order-or-a-moving-rational-return.md#separating-a-power-return)

If $`G(\alpha)=0`$ then $`B(\alpha)\ne0`$ by reduction. The value $`A(\alpha)/B(\alpha)`$ generates $`\mathbb Q(\sqrt{-D})`$. It belongs to $`\mathbb Q(\alpha+\alpha^{-1})`$ because the inversion-invariant rational functions in $`T`$ form $`\mathbb Q(T+T^{-1})`$. More explicitly, in a quadratic extension of the trace field its nontrivial automorphism inverts $`\alpha`$ and fixes this quotient. If the extension is trivial, the conclusion holds directly. The symmetry also ensures $`B(\alpha^{-1})\ne0`$ in the quadratic case. Equation (3) contradicts $`H\ll h`$ for sufficiently small $`h`$.

Consequently $`G(\alpha)`$ is a nonzero algebraic integer with norm divisible by $`p`$. Bounding it over every embedding gives
```math
       \ln p\le d_\alpha\ln W+sH
       \ll \frac{nh\ln W}{\ln(2+1/h)}+sh.
```
Either the second term is of order $`n`$, or $`h\ln W/\ln(2+1/h)\gg1`$. Inverting the latter increasing function of $`h`$ gives (2), including bounded $`W`$.

## Growing degrees with small gaps at both ends

For each integer $`t\ge2`$ put $`b=t^2+1`$ and $`a=t^2+t+1`$. These strides are coprime. The cleared polynomial
```math
 F_t(T)=T^{2a}\big[(T^a-T^{-a})^2+2(T^b-T^{-b})^2\big]
```
is monic with constant coefficient one. Its degree is $`4a`$, and both end gaps have length $`2t`$. Its only unit-circle roots are $`1,-1`$, each of order two. Indeed both squared expressions are nonpositive on the circle and vanish jointly exactly when $`z^{2a}=z^{2b}=1`$. Their leading quadratic terms along the circle have the same sign at each common zero. All other roots are nontorsion units. At any exterior root of modulus $`r`$,
```math
             r^a-r^{-a}\le\sqrt2(r^b+r^{-b}),
             \qquad r^t\le1+2\sqrt2 .
```
Reciprocity bounds the interior moduli in the opposite direction. Every nontorsion factor has logarithmic measure at least the logarithm of (3), while its house is at most $`(1+2\sqrt2)^{1/t}`$. Its degree is therefore $`\gg t`$, uniformly over the factors. The edge joining the two positive vertices of the Newton polygon of $`(X-X^{-1})^2+2(Y-Y^{-1})^2`$ has edge polynomial $`Z^2+2`$ in a primitive edge coordinate. Its roots have modulus $`\sqrt2`$. This family has vanishing relative end gaps and falls outside the cyclotomic-edge hypothesis of the tempered-curve theorem. [Pointwise bound from an end gap](what-a-gap-in-a-modular-power-relation-forces.md#pointwise-bounds-at-every-prime) · [Factor degrees on tempered curves](factor-degrees-on-tempered-curves-and-dehn-filling-trace-fields.md)

These certificates also occur with span comparable to the original width. Fix $`t`$ and a nontorsion root $`\beta`$ of $`F_t`$. A positive proportion of the primes in every sufficiently large dyad $`X<p\le2X`$ have a reduction $`y`$ of $`\beta`$ of order greater than $`\sqrt p`$. Write $`N=\lceil\log_2X\rceil`$. Take primes $`L`$ in $`[N/(4a),N/(3a)]`$. Their number is $`\gg_t N/\ln N`$. The proportion of dyadic primes for which any such $`L`$ divides $`p-1`$ is $`O_t(1/\ln N)`$ by Brun–Titchmarsh and the prime number theorem, summing $`1/(L-1)`$ over this interval. On the remaining high-order reductions every $`L`$ has a unique $`L`$th root $`x_L`$ of $`y`$ in $`\mathbb F_p^\times`$, of the same order as $`y`$. These marks are distinct, since equality for two primes would force the order to divide their nonzero difference. [High-order reductions in each dyad](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

At each $`x_L`$ equation (1) holds with strides $`aL,bL`$. The cleared span $`4aL`$ lies between $`N`$ and $`4N/3`$ and both end gaps are $`2tL=O(n/t)`$. Thus the positive exponent in (1) is absolute across this entire construction. Choosing successively larger dyads for successive $`t`$ gives original-width examples with both relative end gaps tending to zero, all supporting the same lower bound. The positive dyadic proportion for each fixed $`t`$ can depend on $`t`$.
