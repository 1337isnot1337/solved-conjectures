# What a reciprocal root pair costs at a slow prime multiplier

Let $`p`$ be an odd prime, $`n=\lceil\log_2p\rceil`$, and let $`W(T)=\sum_{j<n}(B_j-B'_j)T^j`$ for independent fair bits. Write $`E(x)=-\ln\Pr(W(x)=0)`$. Take any nonempty subset $`U`$ of the multipliers in $`\mathbb F_p^\times`$ of order greater than $`\sqrt p`$. Put $`L=\min_{x\in U}E(x)`$ and
```math
 P_U=\Pr\bigl(W\ne0,\ \exists x\in U:\ W(x)=W(x^{-1})=0\bigr).
```
There are absolute $`\delta,C>0`$ such that at every sufficiently large prime, uniformly in $`U`$ with $`L\le\delta n`$,
```math
 \left|-\ln P_U-L\right|
 \le C\left(1+\frac{L^2}{n\ln(2+n/L)}\right).                         \tag{1}
```
Thus the coefficient of $`L`$ in the reciprocal-pair cost tends to one whenever $`L=o(n)`$. The set $`U`$ may depend on the prime and need not contain the inverse of any of its members.

## One native factor controls all its residue roots

Write $`I\subseteq\{0,\ldots,n-1\}`$ for a mask and $`W_I`$ for the word using only those positions. From a mark with $`E=E(x)\le\delta n`$, the observed-atom lift selects a nontorsion unit $`\alpha`$ with monic minimal polynomial $`P`$, $`P(x)=0\bmod p`$, degree $`d\ll E/\ln(2+n/E)`$ and logarithmic Mahler measure $`H\ll E/n`$. Its small-projection estimate gives, simultaneously for all masks,
```math
 0\le \ln\frac{\Pr(W_I(x)=0)}
                {\Pr(W_I(\alpha)=0)}
 \le Cn\exp[-c\exp(c'n/E)].                                           \tag{2}
```
Here the negative logarithm of the largest binary endpoint atom is at most $`E`$, as required by the lift. Choose $`\delta`$ small enough that $`H`$ is below Smyth's lower bound for nonreciprocal units. Then $`P`$ is reciprocal. A native return implies $`P\mid W_I`$, hence a return at every root of $`P`$ modulo $`p`$, including $`x^{-1}`$. Their simultaneous return can replace the denominator in (2) and the same bounds hold. In particular, at a single mark the extra cost of requiring its inverse is $`o(E)`$ whenever $`E=o(n)`$. [Observed-atom degree and measure bounds, (3)](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [All-mask collision comparison, (1)](when-a-modular-binary-collision-is-already-an-algebraic-collision.md) · [Smyth's nonreciprocal lower bound](https://doi.org/10.1112/blms/3.2.169)

For a sufficiently small absolute $`c_0>0`$, if $`E\le c_0 n\ln\ln n/\ln n`$, the return tests agree for **every** signed word on the window. Indeed any nonzero $`V(\alpha)`$ of such a word has nonzero integral norm of absolute value at most $`n^d e^{(n-1)H}<p`$ by the displayed degree and measure bounds. It therefore cannot vanish at the marked prime. This also explains why imposing other residue roots of the same native polynomial costs nothing throughout this range.

To prove (1), set $`D(s)=1+s^2/[n\ln(2+n/s)]`$. For sufficiently small fixed $`\delta_1>0`$, at most $`\exp(CD(s))`$ eligible marks have $`E(x)\le s\le\delta_1 n`$. Indeed each has a source with the preceding degree and measure caps at $`s`$. In each degree the uniform Dubickas–Konyagin count is $`\exp[O(ds/n+\sqrt d)]`$. At a contributing degree, Dobrowolski's bound implies $`\sqrt d\ll ds/n`$. Summing over degrees up to the greatest contributing degree and counting its at most $`d`$ residue roots per polynomial are absorbed by the same exponential bound. Also Dobrowolski gives $`H\gg 1/\ln^3(2n)`$ for $`d\le n`$, so every such $`E`$ is $`\gg n/\ln^3(2n)`$. [Uniform catalogue from the measured atom](the-least-coefficient-height-of-a-relation-at-a-slow-binary-multiplier.md#all-shorter-coefficient-lists-at-once) · [Dobrowolski's inequality](https://doi.org/10.4064/aa-34-4-391-401)

At a minimizing mark (2) bounds $`P_U`$ below by $`\exp[-L-Cn\exp(-c\exp(c'n/L))]-2^{-n}`$. Its negative logarithm is at most $`L+O(D(L))`$ since $`e^{-c\exp(c'/z)}\ll z^2/\ln(2+1/z)`$ at $`z=L/n`$. For the opposite bound choose a large absolute constant $`A`$. The marks in $`U`$ with $`E(x)\le AL`$ together contribute at most $`\exp[-L+O(D(AL))]`$ by the catalogue. For the others, the folded-polynomial estimate for reciprocal pairs bounds their entire union by $`C(n+1)\exp(-cAL)`$. Taking $`cA>3`$ makes this $`O(e^{-2L})`$ because $`L\gg\ln n`$. Decrease $`\delta`$ so that $`A\delta\le\delta_1`$; then $`D(AL)=O_A(D(L))`$. This proves (1). [Uniform folded-polynomial estimate, (5)](what-a-double-root-in-the-original-prime-cycle-says-about-binary-growth.md#a-root-and-its-inverse-in-the-same-word)

## The rate for a random word over the integers

For $`h>0`$ let $`\mathcal R_n(h)`$ be the event that $`W\ne0`$ and $`W(\alpha)=W(\alpha^{-1})=0`$ for some algebraic number $`\alpha`$ of logarithmic Mahler measure at least $`h`$. All its nonzero roots are algebraic units by the two extreme nonzero coefficients. There are absolute $`C,h_0>0`$ such that for all $`n`$ and $`0<h\le h_0`$,
```math
 \Pr(\mathcal R_n(h))\le C\exp\!\left[-n\left(h-Ch e^{-\pi^2/(2\mathrm e h)}\right)\right].       \tag{3}
```
For $`h`$ attained by a fixed reciprocal unit with $`h<\ln2`$, the endpoint count $`O_\alpha(n^d e^{nh})`$ and Cauchy–Schwarz give $`\Pr(\mathcal R_n(h))\ge \exp[-(h+o_\alpha(1))n]`$ after subtracting $`2^{-n}`$.

First dispose of the case that the minimal polynomial $`P`$ is nonreciprocal. At degrees $`d\le\delta_2 n`$ an exponential upper bound for even one nonreciprocal factor holds for some absolute $`\delta_2>0`$. For higher degrees the two distinct factors $`P,P^*`$ both divide $`W`$, where $`P^*`$ is its monic reciprocal. Modulo two their product is a monic reciprocal degree-$`2d`$ polynomial. At most $`2^d`$ such polynomials exist, each dividing the uniform binary reduction with probability $`2^{-2d}`$ for $`2d<n`$. Summation gives $`O(e^{-cn})`$. The same previous estimate treats simple reciprocal factors above any fixed positive height with exponentially small probability. [Simple reciprocal and low-degree nonreciprocal bounds](when-a-random-signed-difference-has-a-repeated-algebraic-factor.md#opposite-coefficients-and-reciprocal-factors)

Suppose $`nh\ge1`$ and put $`D=\lceil4nh\rceil`$. For monic reciprocal factors of degree $`d\ge D`$ the corresponding mod-two count is at most $`2^{\lceil d/2\rceil}`$, and the probability per factor is $`2^{-d}`$. Their total is $`O(2^{-D/2})`$. At $`d<D`$ group candidates into $`a\le H(P)<2a`$ with $`a=2^i h\le a_0`$ for a sufficiently small absolute $`a_0`$. In the finite scalar Gaussian estimate take $`t`$ nearest $`1/(2a)`$, $`\sigma^2=t/2`$, $`\tau=\sigma e^{-t H(P)}`$ and $`D_v=\sum_{j\in\mathbb Z}e^{-j^2/(2v^2)}`$. It gives
```math
 -\ln\Pr(W(\alpha)=0)
 \ge\frac nt\ln(D_\sigma/D_\tau)+\min(d,n/t)\ln D_\tau .
```
The first term is bounded below by its value at $`H(P)=a`$, which by Poisson summation is at least $`nf(a)`$ for $`f(a)=a-Ca e^{-\pi^2/(2\mathrm e a)}`$. Here $`\pi^2t e^{-2ta}=\pi^2/(2\mathrm e a)+O(a)`$. The second term is at least $`c d\ln(1/a)`$ since $`d\le5na`$ and $`\tau\gg a^{-1/2}`$. This pays for the catalogue $`\exp[O(da+\sqrt d)]`$ and leaves a summable $`e^{-d}`$. Each interval therefore costs $`O(e^{-nf(a)})`$. Choose $`a_0`$ with $`f'(a)\ge1/2`$, and sum the geometric bound across the intervals. The fixed-height exponential tail and $`2^{-D/2}`$ are absorbed for sufficiently small $`h_0`$. When $`nh<1`$ increase $`C`$. [Finite scalar Gaussian estimate, (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression) · [Uniform polynomial count, inequality (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

## The two first-return measurements at the same prime

Fix a nontorsion unit $`\alpha`$ of sufficiently small $`H>0`$. Its polynomial $`P`$ is reciprocal. At every sufficiently large prime with $`P(x)=0\bmod p`$, the norm test gives exact agreement at each prefix between the scalar native walk and the walk at $`(x,x^{-1})`$. Indeed the first coordinate forces native vanishing and the second follows from reciprocity. The same test on the value and derivative, with norm bound $`n^{2d}e^{nH}<p`$, identifies the modular walk at $`(W(x),W'(x))`$ with native vanishing modulo $`P^2`$ at each prefix. These assertions concern returns from zero for the same sequence of digits.

Write $`f_n^{\mathrm{pair}}(x),f_n^{\mathrm{jet}}(x)`$ for the probabilities that the respective walks first return to zero at step $`n`$. Each is the coefficient of the first power of its origin phase in the trace of the tagged $`n`$-step matrix, divided by $`n`$. For fixed $`\alpha`$ both negative logarithms divided by $`n`$ converge along these reductions. For the ratio of their limits, as $`H\to0`$,
```math
 \lim_{p\to\infty:\,P(x)=0}
 \frac{-\ln f_n^{\mathrm{jet}}(x)}{-\ln f_n^{\mathrm{pair}}(x)}
       =2+O\!\left(e^{-\pi^2/(4\mathrm e H)}\right).                   \tag{4}
```
The limits are positive and the excursions exist for all sufficiently large lengths. The scalar first-return rate is $`H+O(H e^{-\pi^2/(2\mathrm e H)})`$. For $`P^2`$ the rate is $`2H+O(H e^{-\pi^2/(4\mathrm e H)})`$. Taking the quotient proves (4). Each source has a high-order reduction at a positive proportion of primes in every sufficiently large dyadic interval, so both observations can be made on the same eligible marks. These bounds compare the two measurements on fixed sources and leave the existence of arbitrarily small positive $`H`$ open. [Scalar first-return rate, (4)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#first-returns-at-the-same-algebraic-unit) · [Origin-phase coefficient and double-root rate, (2) and (5)](when-one-uninterrupted-return-detects-a-double-root.md)
