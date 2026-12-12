# When neighboring multipliers both pass the binary prefix test

Let $`S_L(x)`$ be the set of sums of subsets of $`1,x,\ldots,x^{L-1}`$ in $`\mathbb F_p`$. Write $`Q=\ln p`$ and $`n=\lceil\log_2p\rceil`$. A multiplier **passes** at width $`L`$ if $`|S_L(x)|\le e^{L/2}`$. A **collision** means two distinct binary words have the same sum.

At $`L=\lfloor\sqrt Q\rfloor`$, for all sufficiently large primes and all $`x,a-x`$ of multiplicative order greater than $`2L^2`$, the following hold.

- At $`a=1`$, both pass exactly when $`x^2-x-1=0`$. Their original-width supports then both have size $`F_{n+3}-1=p^{\log_2\varphi+o(1)}`$, where $`\varphi=(1+\sqrt5)/2`$. Both orders exceed $`\sqrt p`$ on a positive proportion of the primes in every sufficiently large dyadic interval.
- At each integer $`2\le a\le434`$, the two multipliers cannot both pass. At $`3\le a\le11`$, passage at one even forces all $`2^L`$ words to be distinct at the other.
- At $`a=1,2`$, if one passes and there is a collision at its neighbor, both marks come from a fixed finite list of algebraic units. Both original supports have a positive exponent in $`p`$. The passing mark has at least $`\exp(n/1000)`$ original sums.

These assertions constrain two multipliers. A passing mark whose neighbors have free prefixes still presents the original single-mark question.

## Comparing two collisions

Fix an integer $`a\ge1`$, constants $`C>0`$ and $`0<\epsilon<1`$, and widths $`1\le L_i\le C\sqrt Q`$. Set
```math
 m_a=\frac1{2\pi}\int_0^{2\pi}\ln^+|a-e^{it}|\,dt,\qquad
 \kappa=\frac{1/2-\ln(4/3)}{\ln3-2\ln(4/3)}=0.405769\ldots .
```
Use $`b_i=L_i`$ for a collision and $`b_i=\kappa L_i`$ for a passing mark. If $`m_a b_1b_2\le(1-\epsilon)Q`$, then for all sufficiently large primes any two monic irreducible factors marked respectively at $`x`$ and $`a-x`$ in the two signed collisions are exact reflections of one another over the integers. A marked factor vanishes at the stated residue. Here $`x,a-x\ne0`$. Trim the outer zeros of a collision's coefficient list and normalize its leading coefficient to one. The resulting polynomial has unit constant coefficient.

For the degree saving, fix a marked factor $`P`$ and a root $`\alpha`$. Every modular prefix relation holds at $`\alpha`$. Indeed if a trimmed relation $`G`$ is coprime to $`P`$, the nonzero integral norm of $`G(\alpha)`$ has absolute value at most $`L^d M(P)^{L-1}\le L^{3L/2}<p`$. Here $`d=\deg P<L`$ and $`M(P)\le\sqrt L`$ by the circle mean square of the signed polynomial. The norm would be divisible by $`p`$. The converse transfer follows by reduction. [Native prefix transfer and the height bound](the-typical-fourier-product-at-the-original-binary-width.md)

In a rational vector space the number of binary sums of a list is at least the number of linearly independent sublists, including the empty one. Delete the last nonzero vector $`v`$ and project the remaining list modulo $`\mathbb Qv`$. In each occupied fiber of the projection, adjoining its translate by $`v`$ adds at least one point. Induction counts the independent sublists omitting $`v`$ and those containing it. A zero vector can be deleted. Among $`L=kd+r`$ consecutive powers of $`\alpha`$, the $`k`$ complete blocks of length $`d`$ are bases, and the last $`r`$ powers are independent. Given $`j`$ fixed independent vectors and $`t`$ remaining bases, there are at least $`(t+1)^{d-j}`$ independent extensions using those bases. The next basis contains $`d-j`$ vectors independent modulo the fixed span. Summing over their subsets proves this bound by binomial induction. Summing over the last $`r`$ powers gives
```math
              |S_L(\alpha)|\ \ge\ (k+1)^{d-r}(k+2)^r.                \tag{1}
```
If $`d\ge L/2`$, the logarithm of the right side is at least $`(L/2)\ln3>L/2`$. At $`L/3\le d\le L/2`$ it is $`L\ln(4/3)+d(\ln3-2\ln(4/3))`$. The remaining case $`d<L/3`$ already satisfies $`d\le\kappa L`$.

Write $`P_1,P_2`$ for the marked factors of degrees $`d_i\le b_i`$ with roots $`\alpha_i,\beta_j`$. The integer resultant of $`P_1(T)`$ and $`P_2(a-T)`$ is divisible by $`p`$. Its absolute value is $`\prod_{i,j}|a-\alpha_i-\beta_j|`$. An elementary sufficient condition for it to vanish is
```math
 (a+2)^{d_1d_2}M(P_1)^{d_2}M(P_2)^{d_1}\lt p .                        \tag{2}
```
This follows by bounding each factor by $`(a+2)\max(1,|\alpha_i|)\max(1,|\beta_j|)`$. The two Mahler factors cost $`e^{O_C(\sqrt Q\ln Q)}`$. Thus (2) alone proves the required lifting for $`1\le a\le9`$ at the standard widths when one mark passes.

For the larger window, suppose along a sequence that the resultant is nonzero. Every root of a trimmed signed polynomial has modulus strictly between $`1/2`$ and $`2`$, by domination at the outer endpoint and reciprocation. Since the product must be at least $`p`$, this gives $`d_1d_2\gg_a Q`$. Consequently both $`d_i\gg_{a,C}\sqrt Q`$, and both logarithmic Weil heights $`\ln M(P_i)/d_i`$ tend to zero. Bilu's theorem makes each conjugate measure converge to uniform circle measure. Their product converges to uniform measure on the two-torus. Integrate $`\max(-K,\ln|a-z-w|)`$ on the compact bidisc of radius two, then let $`K\to\infty`$. The upper limit of the log resultant divided by $`d_1d_2`$ is at most $`m_a`$ by Jensen's circle identity. This contradicts the strict margin. Irreducibility gives $`P_2(T)=(-1)^{d_1}P_1(a-T)`$. Here $`m_1=0.323066\ldots`$ and $`m_a=\ln a`$ for $`a\ge2`$. [Bilu, limit distribution of small points](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf)

At $`a\ge3`$ a shared source cannot exist. Each conjugate $`z`$ of $`\alpha`$ would satisfy $`|a-z|<2`$, hence $`\mathrm{Re}\,z>a-2\ge1`$, contrary to the unit norm. The integer cutoffs follow from $`11<e^{1/\kappa}<12`$ and $`434<e^{1/\kappa^2}<435`$.

## One passing mark and one signed collision

Suppose $`a=1,2`$ and the comparisons above lift both hosts. At a passing mark the log Mahler measure satisfies $`H=\ln M(P)<0.63`$. Indeed the native collision exponent is at most $`1/2`$ by the prefix support. Its reflected Gaussian lower bound exceeds $`1/2`$ at $`H=0.63`$. An order exceeding $`2L_i^2`$ excludes cyclotomic hosts, since a root of unity of degree $`d`$ has order at most $`2d^2`$. [Native Gaussian bound and the numerical cutoff](the-typical-fourier-product-at-the-original-binary-width.md)

There are finitely many possible hosts at the passing mark. Otherwise their degrees would tend to infinity along a subsequence by bounded Mahler measure. Their Weil heights would tend to zero, but their conjugates satisfy $`1/2<|a-z|<2`$. At $`a=1`$ this excludes a neighborhood of $`1`$ and at $`a=2`$ a neighborhood of $`-1`$ on the unit circle, contradicting Bilu's theorem. The reflected marks also belong to a fixed finite list. Each nontorsion unit on either list has an expanding conjugate. Choose a fixed stride so the corresponding power has modulus greater than two. Along that stride the highest differing term dominates, giving linearly many dissociated powers. For a sufficiently short prefix $`\lfloor cQ\rfloor`$ the norm bound above transfers all equalities, since the list and its degrees are fixed. Thus both original-width supports have at least $`p^{c'}`$ points for some absolute $`c'>0`$.

## An explicit gap from one neighboring collision

Suppose the lift above gives a nontorsion unit with conjugates $`z_1,\ldots,z_d`$ and logarithmic Mahler measure $`H`$. For either source, the reflected roots obey $`1/2<|a-z_i|<2`$ with $`a=1,2`$. Then
```math
 H\ge 1/500 .
```
Suppose otherwise. Write $`s_i=z_i/|z_i|`$. The unit norm gives $`\sum_i |\ln |z_i||=2H`$ and $`e^{-H}\le|z_i|\le e^H`$. At distance one, $`|1-z_i|>1/2`$ implies $`|s_i-1|>9/20`$. At distance two, $`|2-z_i|<2`$ implies $`\mathrm{Re}\,z_i>0`$, so $`|s_i+1|>9/20`$. Thus one fixed $`\xi\in\{1,-1\}`$ has $`|s_i-\xi|>9/20`$ throughout.

Put $`w_i=z_i/\max(1,|z_i|)^2`$ and $`\rho=1-1/d`$. For $`i\ne j`$,
```math
 |z_i-z_j|\le\max(1,|z_i|)\max(1,|z_j|)|1-w_i\overline{w_j}|.
```
For points on the same side of the unit circle this follows from $`|1-v\bar w|^2-|v-w|^2=(1-|v|^2)(1-|w|^2)`$ in the disk, after inversion if necessary. For opposite sides there is equality. The bound $`|1-v|\le 2|1-\rho v|/(1+\rho)`$ holds on the closed unit disk by the maximum modulus principle. Since the absolute discriminant is at least one, multiplying over the ordered unequal pairs, taking logarithms and restoring the diagonal terms gives the convergent energy estimate
```math
 \sum_{k\ge1}\frac{\rho^k}{k}\left|\sum_i w_i^k\right|^2
 \le 2(d-1)H+d(d-1)\ln\frac{2}{1+\rho}+d\ln d
 \le d(\ln d+2).
```
Here the series uses $`-\ln|1-v|=\mathrm{Re}\sum_{k\ge1}v^k/k`$ inside the disk. Also $`\left|\sum_i(s_i^k-w_i^k)\right|\le2kH`$.

The order-40 Fejér kernel at $`s_i/\xi`$ is at most $`4/(40|s_i-\xi|^2)<1/2`$. Sum over the roots, expand its Fourier series and apply Cauchy–Schwarz to the energy.
```math
 \frac d2\le 2\sqrt{d(\ln d+2)}
     \left(\sum_{k=1}^{39}k(1-k/40)^2\rho^{-k}\right)^{1/2}
     +4H\sum_{k=1}^{39}k(1-k/40).
```
The two unweighted sums before insertion of $`\rho^{-k}`$ are $`133.25`$ and $`266.5`$. For $`d\ge40000`$ this would give $`d/2\le24\sqrt{d(\ln d+2)}+3`$, impossible at $`40000`$ and thereafter since the right side divided by $`d`$ decreases. For $`4\le d<40000`$, Voutier gives $`H>(\ln\ln d/\ln d)^3/4>1/500`$. The minimum of the expression on the closed interval occurs at an endpoint. A cubic irreducible unit is nonreciprocal and satisfies Smyth's stronger bound. For a quadratic unit, nonreal roots give a root of unity by Kronecker, and real roots of a nontorsion unit give $`M\ge(1+\sqrt5)/2`$ by the integral trace and constant term. Degree one gives only torsion units. [Voutier's effective bound](https://doi.org/10.4064/aa-74-1-81-95) · [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169)

At the passing mark all original $`n`$-bit equalities lift because $`n^d e^{(n-1)H}<p`$ for $`d=O(\sqrt Q)`$ and $`H<0.63<\ln2`$. The native collision exponent is at least $`\ln(D_{1/\sqrt2}/D_{e^{-H}/\sqrt2})`$, where $`D_v=\sum_{j\in\mathbb Z}e^{-j^2/(2v^2)}`$. For $`0\le s\le1/500`$ the derivative of this bound in $`s`$ is at least $`4\exp(-e^{1/250})/(1+\sqrt\pi)>1/2`$, from the two first nonconstant terms and the Gaussian integral bound on the denominator. Monotonicity gives a rate of at least $`1/1000`$. At every width one has $`-\ln u_n\ge n\inf_j(-\ln u_j)/j`$, and $`|S_n|\ge1/u_n`$. This proves the explicit original-width support bound. [Reflected collision bound](the-typical-fourier-product-at-the-original-binary-width.md)

## The complete double-passing list

For $`a=1,2`$, assume both marks pass at their specified widths and have respective orders exceeding $`2L_i^2`$. Throughout the two-passing window above the exact classification is
```math
 \begin{array}{ll}
  a=1:& x^2-x-1=0\ \text{and }\min(L_1,L_2)\ge35,
  \\ a=2:& \text{no such marks}.
 \end{array}                                                         \tag{3}
```
Indeed, for the common algebraic pair $`\alpha+\beta=a`$, Beukers and Zagier give $`h(\alpha)+h(\beta)\ge\frac12\ln\varphi`$ unless $`\alpha^{-1}+\beta^{-1}=a`$. The latter condition forces $`\alpha\beta=1`$, giving sixth roots of unity at $`a=1`$ and $`\alpha=\beta=1`$ at $`a=2`$. The former gives $`d\le5`$ since both heights have coordinate degree $`d`$ and $`d(h(\alpha)+h(\beta))<1.26`$. [Beukers and Zagier, Corollary 2.1](https://webspace.science.uu.nl/~beuke106/heights.pdf#page=3)

The finite certificate uses the rational upper bound $`M(P),M(P(a-T))<47/25`$. Enumerate monic unit polynomials of degrees two through five using $`|p_i|\le\lfloor(47/25)\binom di\rfloor`$. For each constant and value $`P(a)`$ in $`\{-1,1\}`$, the coefficient of $`T`$ is determined by the others. Impose the same coefficient bounds on the reflection. For the polynomial with roots the $`m`$th powers of the roots, apply the coefficient test with $`(47/25)^m`$ at $`m=1,2,\ldots,128`$ through powers of two. Graeffe squaring only uses integer arithmetic. Test the survivors for degree-one and degree-two rational factors by monic division. The resulting irreducible list at $`a=2`$ is empty. The list at $`a=1`$, up to reflection, consists of
```math
 T^2-T-1,\quad T^2-T+1,\quad T^3-2T^2+T-1,\quad
 T^4-2T^3+T-1,\quad P_*(T)=T^4-2T^3+2T^2-T+1 .
```
Only the cubic has a different reflection, $`T^3-T^2+1`$. The verifier checks every candidate by integer inequalities. [Reproduce the enumeration and carry bounds](verify_neighboring_binary_prefixes.py)

The cyclotomic quadratic is ineligible. The cubic and first quartic each have a real root $`5/3<r<2`$, by their opposite signs at these endpoints. For $`1<r<2`$, the two maps $`t\mapsto(t+b)/r`$, $`b=0,1`$, cover $`[0,1/(r-1)]`$ by their images. After $`L`$ iterations the same interval is covered by $`|S_L(r)|`$ intervals of relative length $`r^{-L}`$. Thus $`|S_L(r)|\ge r^L>e^{L/2}`$ for these two hosts, excluding the cubic pair as well.

For $`P_*`$, track a signed difference word by its coefficient vector $`v=(a,b,c,d)`$ in the power basis. A step with digit $`s\in\{-1,0,1\}`$ has new state $`(s-d,a+d,b-2d,c+2d)`$ and multiplicity $`1,2,1`$, respectively, for two independent binary words before dividing by four. Every intermediate state of a zero return satisfies $`|v(z)|\le1/\big||z|-1\big|`$ at every conjugate $`z`$, by summing forward at contracting roots and backward at expanding ones. Lagrange interpolation with the four polynomials $`P_*(T)/((T-z)P_*'(z))`$ gives coordinate bounds $`(5,7,9,5)`$. The verifier proves these by rational enclosures on the four radius-$`1/1000`$ discs centered at $`1.0707\pm0.7587i`$ and $`-0.0707\pm0.7587i`$, isolating one root in each by Rouché's theorem.

Inside $`[-10,10]^4`$ there are 8,537 reachable states and 1,119 from which zero is reachable. Their intersection has 69 states. For the weighted adjacency matrix $`A`$ on this intersection the largest row sum of $`A^{40}`$ is exactly $`2301480418519592<(2.425)^{40}`$. Consequently the collision probability $`u_L=(A^L)_{00}/4^L`$ has asymptotic upper exponential rate at most $`2.425/4<e^{-1/2}`$. Concatenating zero returns gives $`u_{jL}\ge u_L^j`$. Therefore $`u_L\le(2.425/4)^L`$ at every length, which excludes $`P_*`$.

For either golden root, the native binary count is $`F_{L+3}-1`$, with $`F_1=F_2=1`$. Indeed carrying $`\varphi^j+\varphi^{j+1}=\varphi^{j+2}`$ gives the same equalities as for the Fibonacci weights $`F_{j+2}`$, whose subset sums fill the integer interval from zero to $`F_{L+3}-2`$. Equality of the golden and Fibonacci partitions follows by comparing reduced words with no adjacent ones. The verifier checks that this count exceeds $`e^{L/2}`$ for $`1\le L\le34`$ and is below it thereafter by Binet's formula. For a nonzero signed word of width $`m`$, the absolute quadratic norm is $`O(\varphi^m)`$ by the two geometric series. This is less than $`p`$ throughout the prescribed prefixes and at $`m=n`$, since $`\varphi<2`$. This proves (3) and the original-width count. [Counting the golden words](the-exact-fibonacci-minimum-for-radicals-of-totally-real-and-cm-units.md#counting-the-golden-words-and-the-equality-cases)

The golden roots satisfy $`1-x=-x^{-1}`$. On split primes remove those at which **either** golden mark has order at most $`\sqrt p`$. In a dyad $`X<p\le2X`$, orders up to $`Y=\sqrt X/\ln^2X`$ cost $`o(X/\ln X)`$ primes by taking the product of the nonzero norms of $`\varphi^j-1`$ for $`j\le Y`$. Orders in $`(Y,\sqrt{2X}]`$ cost $`o(X/\ln X)`$ by Ford's divisor-interval estimate for $`p-1`$. Split primes have density one half, giving the claimed simultaneous examples. [Square-root order sieve](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [Ford, Theorems 1(v) and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12)

Finally, replacing $`x`$ by $`-x`$ preserves each support size by complementing the odd-position bits and translating the sum. For the passing marks of order above $`\sqrt p`$ at standard width, there are at most two ordered pairs $`(x,x+1)`$, whose starts solve $`x^2+x-1=0`$. No pair has an additive difference in $`\{2,\ldots,434\}`$. Indeed the order of $`-x`$ remains above $`\sqrt p/2>2L^2`$. Removing at most two marks leaves cyclic gaps at least 435. In particular every interval of 435 consecutive residues contains at most one remaining passing mark.
