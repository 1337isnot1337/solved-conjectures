# Scalar colorings at degree-scale periods in the Coxeter family

Let $`f=X^3-X-1`$, $`f^*=1-X^2-X^3`$, and let $`\vartheta`$ be the real root of $`f`$. For $`h\ge8`$, write $`H_h`$ for the irreducible Salem factor of
```math
                P_h(X)=\frac{X^h f(X)-f^*(X)}{X-1}.
```
For each period $`n`$ take $`h`$ uniformly in $`n\le h<2n`$. In this range $`\deg H_h=h+O(1)`$. Write $`S_n(H)=|\mathop{\mathrm{Res}}(H,\Phi_n)|`$. As the period tends to infinity,
```math
 \frac{1}{n}\sum_{h=n}^{2n-1}
 \left|\frac{\log S_n(H_h)}{\varphi(n)}-\log\vartheta\right|\longrightarrow 0 .
```
In particular this holds on both the power-of-two and power-of-three towers. On either tower, write $`H_h=X^{e_h}Q_h(X+X^{-1})`$ and let $`\Psi_n`$ be the minimal polynomial of a primitive trace $`\zeta_n+\zeta_n^{-1}`$. For each fixed $`0<\epsilon<\log\vartheta`$, all but $`o(n)`$ exponents in the interval admit one integer trace $`a`$ and an odd modulus $`b`$ such that
```math
 b\mid\gcd(Q_h(a),\Psi_n(a)),\qquad
 \log b\ge\frac{(\log\vartheta-\epsilon)\varphi(n)}{(1+\sqrt{1+24(n-1)})/2}.
```
Thus the symmetric and antisymmetric reflection sections each contain at least $`\exp(c\sqrt n)`$ words for an absolute $`c>0`$. The result applies to a family whose measures approach $`\vartheta`$ from below. Uniform positivity for arbitrary reciprocal units of increasing degree remains the question in Lehmer's problem. [Coxeter formula, Salem factor and degree bounds](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2).

Consequently, for a set of exponents $`h`$ of natural density one, take the two periods to be the largest powers of two and three at most $`h`$. Each period admits its own modulus with $`\log b\gg\sqrt{\deg H_h}`$. For the dyadic claim sum the $`o(2^k)`$ exceptional exponents across dyadic blocks. For the ternary claim each block $`[3^k,3^{k+1})`$ consists of two complete residue intervals. The numerator agrees on primitive roots at congruent exponents and the cyclotomic corrections are uniformly $`O(\log n)`$. The same geometric summation applies. Intersecting the two density-one sets keeps density one. These conclusions also hold for relative density one among the exponents giving irreducible $`P_h`$, since those exponents occupy seven residue classes modulo thirty. [Coxeter irreducibility classes, Corollary 1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=3).

## Averaging over primitive roots of unity

For a fixed exponent, averaging over prime periods gives a complementary uniform estimate. Every sufficiently large Coxeter exponent has a prime period with exponential primitive norm by a constant times the logarithm of the exponent. [Sharp worst-case size of the first prime period](the-first-exponential-prime-period-has-logarithmic-worst-case-size.md).

Put $`A(X,Y)=Yf(X)-f^*(X)`$. On the unit circle $`|f^*(x)|=|f(x)|`$, and $`f`$ has no unit-circle zero. Jensen's formula in $`Y`$ gives $`m(A)=m(f)=\log\vartheta`$, where $`m`$ denotes logarithmic Mahler measure. For $`n>30`$, $`A`$ has no zeros at pairs $`(x,y)`$ with $`x`$ primitive of order $`n`$ and $`y\in\mu_n`$, the group of $`n`$th roots of unity. Indeed $`y=x^h`$ for some $`h\ge8`$, and the cyclotomic factors of $`P_h`$ have orders in $`\{2,3,5,8,12,18,30\}`$. [Gross, Hironaka and McMullen, Theorem 1.1](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2).

For a function $`G`$ on the two-torus, denote by $`V_h(G)`$ its average at $`(x,x^h)`$ over primitive $`x`$ of order $`n`$. For continuous $`G`$ we have
```math
             \mathbb E_h\,\big|V_h(G)-\textstyle\int G\big|\longrightarrow0
```
with respect to normalized Haar measure in the integral. To see this, consider a character $`X^uY^v`$. If $`v=0`$ and $`u\ne0`$, its average is the Ramanujan sum $`c_n(u)/\varphi(n)`$, whose absolute value is at most $`\gcd(n,|u|)/\varphi(n)`$. If $`v\ne0`$, orthogonality in $`h`$ gives
```math
 \mathbb E_h |V_h(X^uY^v)|^2
 \le \frac{\#\{(x,x'):\ \mathrm{ord}(x)=\mathrm{ord}(x')=n,\ x^v=(x')^v\}}{\varphi(n)^2}
 \le \frac{|v|}{\varphi(n)} .
```
Uniform trigonometric approximation now gives the assertion.

Put $`G_T=\max\{-T,\log|A|\}`$, extended continuously across zeros. Dimitrov's square-grid theorem says the sum of $`\log|A|`$ over the nonzero evaluations on $`\mu_n^2`$, divided by $`n^2`$, tends to $`m(A)`$. The grid has at most $`n`$ zeros since $`A`$ is linear in $`Y`$ with nonzero coefficient on the unit circle. Ordinary grid equidistribution for $`G_T`$ therefore gives
```math
 \lim_{n\to\infty}\frac{1}{n^2}\!
 \sum_{\substack{(x,y)\in\mu_n^2\\ A(x,y)\ne0}}
       (G_T(x,y)-\log|A(x,y)|)=\int G_T-m(A).
```
The summands are nonnegative. Conditioning on primitive $`x`$ increases the upper bound by a factor at most $`n/\varphi(n)`$. For each such $`x`$, $`x^h`$ traverses all $`y\in\mu_n`$ exactly once. If $`n/\varphi(n)\le K`$, the triangle inequality and the continuous result bound the limit superior of $`\mathbb E_h|V_h(\log|A|)-m(A)|`$ by $`(K+1)(\int G_T-m(A))`$. Integrability of $`\log|A|`$ sends this quantity to zero as $`T\to\infty`$. This uses the square-grid theorem for the one fixed polynomial $`A`$. [Dimitrov, Theorem 1 and formulation (B)](https://arxiv.org/abs/1611.04664).

It remains to consider a sequence with $`\varphi(n)/n\to0`$. For each primitive $`x`$ put $`R=f^*(x)/f(x)`$ and let $`y_0\in\mu_n`$ have nearest argument to $`R`$. The algebraic integer $`A(x,y_0)`$ belongs to $`\mathbb Q(\zeta_n)`$, is nonzero, and has all conjugates bounded by six. Its nonzero integral norm therefore gives $`|A(x,y_0)|\ge 6^{1-\varphi(n)}`$. Since $`|f(x)|\le3`$ and the angular separation is at most $`\pi/n`$, monotonicity of sine on $`[0,\pi/2]`$ gives
```math
              2\ge |R^n-1|\ge |R-y_0|\ge 6^{1-\varphi(n)}/3 .
```
Taking the product over $`y\in\mu_n`$ now yields
```math
 \frac1n\sum_{y\in\mu_n}\log|A(x,y)|
       = \log|f(x)|+\frac1n\log|R^n-1|
       = \log|f(x)|+O(\varphi(n)/n).
```
Averaging over primitive $`x`$ gives $`\mathbb E_h V_h(\log|A|)\to m(A)`$, by continuity of $`\log|f|`$ on the circle and the character estimate above. For fixed $`T`$ the positive part of $`V_h(\log|A|)-m(A)`$ is bounded by $`|V_h(G_T)-\int G_T|+\int G_T-m(A)`$. First let $`n`$ grow, then let $`T`$ grow. The positive deviations vanish in mean, and convergence of the signed mean gives the same for the negative deviations. Every sequence of periods has a subsequence with bounded $`n/\varphi(n)`$ or one with $`\varphi(n)/n\to0`$. Applying this to any proposed exceptional subsequence proves convergence at all periods.

Finally $`\varphi(n)V_h(\log|A|)=\log\Phi_n(1)+\log S_n(P_h)`$. Passing to $`H_h`$ costs $`O(\log n)`$ uniformly in $`h`$. Each of the seven possible cyclotomic factors is simple. For each fixed order $`j`$ in that list and $`n>30`$, its resultant with $`\Phi_n`$ has absolute value one unless $`n/j`$ is a prime power $`p^k`$, in which case it is $`p^{\varphi(j)}`$. Also $`\Phi_n(1)\le n`$. Division by $`\varphi(n)`$ proves the claimed convergence.

## Other fixed nonreciprocal seeds

Fix a nonconstant monic $`F\in\mathbb Z[X]`$ with $`F(0)\ne0`$, no zeros on the unit circle, and $`\gcd(F,F^*)=1`$. For either fixed sign let $`J_h`$ be the product of all noncyclotomic factors of $`X^hF\pm F^*`$, with multiplicities. The same argument gives
```math
 \lim_{n\to\infty}\frac1n\sum_{h=n}^{2n-1}
       \left|\frac{\log S_n(J_h)}{\varphi(n)}-m(F)\right|=0 .
```
Indeed the cyclotomic orders are bounded in terms of $`F`$ and these factors are simple for all sufficiently large $`h`$. Hence at sufficiently large $`n`$ there are no zeros on the primitive slice, and removal of the factors costs $`O_F(\log n)`$ in the unnormalized log resultant. The grid proof uses $`A=YF\pm F^*`$, with the bound $`2\|F\|_1`$ for all conjugates and $`R=\mp F^*(x)/F(x)`$. The norm argument, both mean estimates and Jensen's evaluation apply with these substitutions. [Elementary bound for cyclotomic orders and multiplicities](short-period-groups-of-salem-automorphisms.md#a-prescribed-period-for-every-fixed-nonreciprocal-pisot-seed).

In particular every fixed monic irreducible nonreciprocal seed with nonzero constant term qualifies. A unit-circle zero would be shared with the reciprocal polynomial, contradicting irreducibility and nonreciprocity. Smyth's theorem gives the common lower bound $`m(F)\ge\log\vartheta`$ on the resulting limiting rates. The convergence threshold may depend on $`F`$. The resultant counts all the noncyclotomic factors of the specialization together. [Smyth's nonreciprocal lower bound](https://doi.org/10.1112/blms/3.2.169).

## Realizing the norm by scalar traces

Take $`n=\ell^k>30`$ with $`\ell=2`$ or $`3`$. Every prime $`p\ne\ell`$ that divides $`S_n(H_h)`$ satisfies $`p\equiv\pm1\bmod n`$. Consequently all primitive traces lift to $`\mathbb Z_p`$ and have distinct reductions. [Prime-power trace splitting for this family](trace-degrees-in-the-subplastic-coxeter-family.md#the-finite-field-computation).

The ramified prime costs at most $`6\log\ell`$. To see this, set $`D_h=X^h f-f^*`$. Its multiplicity $`s`$ at one modulo $`\ell`$ is the order of $`X^hf/f^*-1`$ there. The logarithmic derivative of $`X^hf/f^*`$, multiplied by $`Xff^*`$, is
```math
              L_h=h f f^*+X(f'f^*-f(f^*)').
```
This polynomial has degree at most six and is nonzero in either characteristic. Its constant term first forces $`h=0\bmod\ell`$ if it vanishes identically, and then $`(f^*/f)'(0)=1`$ excludes vanishing. Since $`f(1)=f^*(1)=-1`$, differentiation gives $`s-1\le6`$. Thus $`P_h`$ has multiplicity $`t=s-1\le6`$ at one in the residue field. At a primitive $`\ell^k`$th root $`z`$, $`z-1`$ is a uniformizer with $`v_{z-1}(\ell)=\varphi(n)>6`$. In the expansion of $`P_h(1+(z-1))`$ the term of degree $`t`$ is uniquely least in valuation. Total ramification gives $`v_\ell(S_n(P_h))=t`$, which also bounds $`v_\ell(S_n(H_h))`$ by multiplicativity.

For an unramified contributing $`p`$, let $`D`$ be the primitive roots $`z\in\overline{\mathbb F}_p`$ of order $`n`$ where $`H_h(z)=0`$. For each $`\xi\in\mu_n\setminus\{1\}`$ in this field, an ordered pair $`z,\xi z\in D`$ forces
```math
        f^*(\xi z) f(z)-\xi^h f^*(z)f(\xi z)=0 .
```
The polynomial on the left has degree at most six in $`z`$. Its constant term could vanish only for $`\xi^h=1`$. In that case an identity of polynomials would give $`(f^*/f)(\xi X)=(f^*/f)(X)`$, and differentiation at zero forces $`\xi=1`$. Thus each nonidentity ratio occurs at most six times and
```math
                |D|(|D|-1)\le 6(n-1),\qquad
                |D|\le r_n=\frac{1+\sqrt{1+24(n-1)}}2 .
```
For the $`p`$-adic primitive traces $`t`$ put $`u_p=\max_t v_p(Q_h(t))`$. Each positive summand corresponds to two distinct members of $`D`$. The full norm counts each trace twice, so $`v_p(S_n(H_h))\le r_n u_p`$. Choose a maximizing trace modulo $`p^{u_p}`$ and combine these choices by the Chinese remainder theorem. The resulting $`b=\prod_{p\ne\ell}p^{u_p}`$ and $`a\bmod b`$ have $`b\mid Q_h(a),\Psi_n(a)`$ and
```math
                r_n\log b\ge \log S_n(H_h)-6\log\ell .
```
All contributing unramified primes are odd because $`n>30`$ and $`p\equiv\pm1\bmod n`$. Apply the mean convergence with tolerance $`\epsilon/2`$ and absorb the bounded loss. The recurrence $`w_{i+2}=aw_{i+1}-w_i\bmod b`$ gives exact-period generators of both reflection sections, with $`b`$ distinct multiples in each. [Construction of the two words](scalar-colorings-at-prime-times-dyadic-lengths.md#recovering-the-modulus-and-the-primitive-word).

In fact the recurrence has $`b^2-1`$ nonzero initial states, and every one gives a word of exact period $`n`$. Its shift matrix $`C`$ satisfies $`\Phi_n(C)=0`$ since $`C+C^{-1}=aI`$ and $`\Psi_n(a)=0\bmod b`$. Thus $`C^n=I`$. For $`1\le j<n`$, each residue-field eigenvalue of $`C`$ at a prime of $`b`$ has exact order $`n`$, so $`\det(C^j-I)`$ is a unit modulo $`b`$. Only the zero state can be fixed by an earlier shift. This counts exactly $`(b^2-1)/n`$ orbits of length $`n`$ and $`b-1`$ nonzero words in each of the two indicated reflection lines.

There are genuinely exceptional exponents even at these periods. For $`h\equiv1\bmod n`$, the numerator agrees on primitive roots with $`Xf-f^*=(X+1)(X^3-1)`$. Hence $`S_n(P_h)`$ equals the resultant of $`(X+1)\Phi_3(X)`$ with $`\Phi_n`$ in absolute value. On either pure tower its only possible prime divisor is the ramified prime. [Exact product, valuation and root-count checks](verify_prime_cycle_averaging.gp).
